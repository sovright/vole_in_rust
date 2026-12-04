//! UOV (Unbalanced Oil and Vinegar, Round 3 `ov-Ip-pkc`: GF(256), N=119, M=45)
//! key generation, expansion, constant-time public map evaluation, deterministic preimage derivation,
//! and QuickSilver circuit evaluation.

use aes::cipher::{BlockEncrypt, KeyInit};
use aes::{Aes128, Block};
use zeroize::Zeroize;

use crate::gf::{embed_gf256, gf256_inv, gf256_mul, Poly128};
use crate::shake::Shake;
use crate::voleith::quicksilver::{QsBackend, QS_CHALLENGE_BYTES};

pub const N: usize = 119; // number of variables (preimage length)
pub const M: usize = 45; // number of equations (target length)
pub const O: usize = M; // oil variables
pub const V: usize = N - O; // 74 vinegar variables

pub const SECRET_KEY_BYTES: usize = 32;
pub const PK_SEED_BYTES: usize = 16;

pub const fn triangle(n: usize) -> usize {
    n * (n + 1) / 2
}

pub const PK_P1_BYTES: usize = M * triangle(V); // 45 * 2775 = 124875
pub const PK_P2_BYTES: usize = M * V * O; // 45 * 74 * 45 = 149850
pub const PK_P3_BYTES: usize = M * triangle(O); // 45 * 1035 = 46575
pub const PUBLIC_KEY_BYTES: usize = PK_SEED_BYTES + PK_P3_BYTES; // 46591
pub const EXPANDED_PUBLIC_KEY_BYTES: usize = M * triangle(N); // 321300
pub const PUBLIC_KEY_DIGEST_BYTES: usize = 32;

pub type Target = [u8; M];
pub type Preimage = [u8; N];
pub type SecretKeyBytes = [u8; SECRET_KEY_BYTES];
pub type PublicKeyBytes = [u8; PUBLIC_KEY_BYTES];
pub type PublicKeyDigest = [u8; PUBLIC_KEY_DIGEST_BYTES];

const PREIMAGE_DST: &[u8] = b"pqov-derive-preimage";

/// Generate fresh secret key bytes from the OS CSPRNG.
pub fn generate_secret_key_bytes() -> SecretKeyBytes {
    let mut bytes = [0u8; SECRET_KEY_BYTES];
    getrandom::getrandom(&mut bytes).expect("OS RNG failed");
    bytes
}

/// PQOV AES-128-CTR PRNG with 12-byte zero nonce and big-endian 32-bit counter in bytes 12..16.
fn pqov_aes128ctr_gen(pk_seed: &[u8; PK_SEED_BYTES], out: &mut [u8]) {
    let cipher = Aes128::new(pk_seed.into());
    let mut ctr = 0u32;
    let mut pos = 0usize;
    while pos < out.len() {
        let mut blk = [0u8; 16];
        blk[12..16].copy_from_slice(&ctr.to_be_bytes());
        let mut block = Block::from(blk);
        cipher.encrypt_block(&mut block);
        let take = (out.len() - pos).min(16);
        out[pos..pos + take].copy_from_slice(&block[..take]);
        pos += take;
        ctr += 1;
    }
}

/// Expanded UOV public key.
#[derive(Clone)]
pub struct PublicKey {
    expanded: Box<[u8]>, // EXPANDED_PUBLIC_KEY_BYTES = P1 || P2 || P3
    digest: PublicKeyDigest,
}

impl PublicKey {
    /// Expand a compressed public key (`pk_seed || P3`).
    pub fn from_bytes(bytes: &PublicKeyBytes) -> Self {
        let mut expanded = vec![0u8; EXPANDED_PUBLIC_KEY_BYTES].into_boxed_slice();
        let pk_seed: &[u8; PK_SEED_BYTES] = bytes[0..PK_SEED_BYTES].try_into().unwrap();
        pqov_aes128ctr_gen(pk_seed, &mut expanded[0..PK_P1_BYTES + PK_P2_BYTES]);
        expanded[PK_P1_BYTES + PK_P2_BYTES..].copy_from_slice(&bytes[PK_SEED_BYTES..]);

        let mut hasher = Shake::new_256();
        hasher.update(bytes);
        let digest = hasher.finalize_array();

        Self { expanded, digest }
    }

    /// SHAKE256 digest of the compressed public key.
    pub fn digest(&self) -> &PublicKeyDigest {
        &self.digest
    }

    pub(crate) fn expanded(&self) -> &[u8] {
        &self.expanded
    }

    /// Constant-time evaluation of the public map `P(preimage)`.
    pub fn eval(&self, preimage: &Preimage) -> Target {
        let mut out = [0u8; M];
        let mut p1_off = 0usize;
        let mut p2_off = PK_P1_BYTES;
        let mut p3_off = PK_P1_BYTES + PK_P2_BYTES;

        for i in 0..V {
            let xi = preimage[i];
            for j in i..V {
                let prod = gf256_mul(xi, preimage[j]);
                let coeffs = &self.expanded[p1_off..p1_off + M];
                for k in 0..M {
                    out[k] ^= gf256_mul(prod, coeffs[k]);
                }
                p1_off += M;
            }
            for j in V..N {
                let prod = gf256_mul(xi, preimage[j]);
                let coeffs = &self.expanded[p2_off..p2_off + M];
                for k in 0..M {
                    out[k] ^= gf256_mul(prod, coeffs[k]);
                }
                p2_off += M;
            }
        }
        for i in V..N {
            let xi = preimage[i];
            for j in i..N {
                let prod = gf256_mul(xi, preimage[j]);
                let coeffs = &self.expanded[p3_off..p3_off + M];
                for k in 0..M {
                    out[k] ^= gf256_mul(prod, coeffs[k]);
                }
                p3_off += M;
            }
        }
        out
    }
}

/// Expanded UOV secret key, alongside its compressed and expanded public key.
pub struct SecretKey {
    sk_seed: SecretKeyBytes,
    o_mat: Box<[u8]>, // V * O = 3330 bytes, col-major: col j at [j*V .. (j+1)*V]
    p1: Box<[u8]>,    // PK_P1_BYTES
    s_mat: Box<[u8]>, // PK_P2_BYTES = V * O * M bytes: S[i, j, k] at ((i * O + j) * M + k)
    pk_bytes: Box<PublicKeyBytes>,
    expanded_pk: PublicKey,
}

impl SecretKey {
    /// Expand the key pair from the 32-byte compact secret key.
    pub fn from_bytes(sk_seed: &SecretKeyBytes) -> Self {
        // 1. pk_seed || O <- SHAKE256(sk_seed)
        let mut buf = vec![0u8; PK_SEED_BYTES + V * O];
        let mut h = Shake::new_256();
        h.update(sk_seed);
        h.finalize_into(&mut buf);

        let pk_seed: [u8; PK_SEED_BYTES] = buf[0..PK_SEED_BYTES].try_into().unwrap();
        let o_mat = buf[PK_SEED_BYTES..].to_vec().into_boxed_slice();

        // 2. P1 || P2 <- AES-128-CTR(pk_seed)
        let mut p1_p2 = vec![0u8; PK_P1_BYTES + PK_P2_BYTES];
        pqov_aes128ctr_gen(&pk_seed, &mut p1_p2);
        let p1 = p1_p2[0..PK_P1_BYTES].to_vec().into_boxed_slice();
        let mut s_mat = p1_p2[PK_P1_BYTES..].to_vec().into_boxed_slice();

        // 3. T = P1 * O + P2 (stored in s_mat)
        // P1[i, k] for 0 <= i <= k < V is at offset M * (i*V - i*(i-1)/2 + (k-i))
        let mut p1_off = 0usize;
        for i in 0..V {
            for k in i..V {
                let p1_ik = &p1[p1_off..p1_off + M];
                for j in 0..O {
                    let o_kj = o_mat[j * V + k];
                    let dst = &mut s_mat[(i * O + j) * M..(i * O + j + 1) * M];
                    for eq in 0..M {
                        dst[eq] ^= gf256_mul(p1_ik[eq], o_kj);
                    }
                }
                p1_off += M;
            }
        }

        // 4. P3 = UT(O^T * T)
        let mut pk_bytes = Box::new([0u8; PUBLIC_KEY_BYTES]);
        pk_bytes[0..PK_SEED_BYTES].copy_from_slice(&pk_seed);
        let p3 = &mut pk_bytes[PK_SEED_BYTES..];

        let mut p3_off = 0usize;
        for a in 0..O {
            for b in a..O {
                let dst = &mut p3[p3_off..p3_off + M];
                if a == b {
                    for i in 0..V {
                        let o_ia = o_mat[a * V + i];
                        let t_ia = &s_mat[(i * O + a) * M..(i * O + a + 1) * M];
                        for eq in 0..M {
                            dst[eq] ^= gf256_mul(o_ia, t_ia[eq]);
                        }
                    }
                } else {
                    for i in 0..V {
                        let o_ia = o_mat[a * V + i];
                        let o_ib = o_mat[b * V + i];
                        let t_ib = &s_mat[(i * O + b) * M..(i * O + b + 1) * M];
                        let t_ia = &s_mat[(i * O + a) * M..(i * O + a + 1) * M];
                        for eq in 0..M {
                            dst[eq] ^= gf256_mul(o_ia, t_ib[eq]) ^ gf256_mul(o_ib, t_ia[eq]);
                        }
                    }
                }
                p3_off += M;
            }
        }

        // 5. S = T + P1^T * O (adds P1[k, i] * O[k, j] for 0 <= k <= i < V)
        let mut p1_off = 0usize;
        for k in 0..V {
            for i in k..V {
                let p1_ki = &p1[p1_off..p1_off + M];
                for j in 0..O {
                    let o_kj = o_mat[j * V + k];
                    let dst = &mut s_mat[(i * O + j) * M..(i * O + j + 1) * M];
                    for eq in 0..M {
                        dst[eq] ^= gf256_mul(p1_ki[eq], o_kj);
                    }
                }
                p1_off += M;
            }
        }

        let expanded_pk = PublicKey::from_bytes(&pk_bytes);
        Self {
            sk_seed: *sk_seed,
            o_mat,
            p1,
            s_mat,
            pk_bytes,
            expanded_pk,
        }
    }

    pub fn to_bytes(&self) -> SecretKeyBytes {
        self.sk_seed
    }

    pub fn public_key_bytes(&self) -> &PublicKeyBytes {
        &self.pk_bytes
    }

    pub fn expanded_public_key(&self) -> &PublicKey {
        &self.expanded_pk
    }

    /// Deterministically derive a preimage `w` such that `P(w) = target`.
    pub fn derive_preimage(&self, target: &Target) -> Preimage {
        let mut h_prefix = Shake::new_256();
        h_prefix.update(target);
        h_prefix.update(&self.sk_seed);
        h_prefix.update(PREIMAGE_DST);

        for attempt in 0u16..256 {
            let ctr = attempt as u8;
            let mut h_v = h_prefix.clone();
            h_v.update_byte(ctr);
            let vinegar: [u8; V] = h_v.finalize_array();

            // Build linear system A * x_o = rhs over GF(256), where A is M x O (45 x 45).
            // A[eq][j] = sum_{i=0}^{V-1} vinegar[i] * S[i, j, eq]
            let mut aug = [[0u8; O + 1]; M];
            for i in 0..V {
                let vi = vinegar[i];
                for j in 0..O {
                    let s_ij = &self.s_mat[(i * O + j) * M..(i * O + j + 1) * M];
                    for eq in 0..M {
                        aug[eq][j] ^= gf256_mul(vi, s_ij[eq]);
                    }
                }
            }

            // rhs = target ^ P1(vinegar)
            let mut rhs = *target;
            let mut p1_off = 0usize;
            for i in 0..V {
                let vi = vinegar[i];
                for j in i..V {
                    let prod = gf256_mul(vi, vinegar[j]);
                    let coeffs = &self.p1[p1_off..p1_off + M];
                    for eq in 0..M {
                        rhs[eq] ^= gf256_mul(prod, coeffs[eq]);
                    }
                    p1_off += M;
                }
            }
            for eq in 0..M {
                aug[eq][O] = rhs[eq];
            }

            if let Some(x_o) = solve_gf256_system(&mut aug) {
                let mut w = [0u8; N];
                w[0..V].copy_from_slice(&vinegar);
                w[V..N].copy_from_slice(&x_o);
                // w[0..V] ^= O * x_o
                for j in 0..O {
                    let xj = x_o[j];
                    let o_col = &self.o_mat[j * V..(j + 1) * V];
                    for i in 0..V {
                        w[i] ^= gf256_mul(o_col[i], xj);
                    }
                }
                return w;
            }
        }

        panic!("UOV preimage derivation failed after 256 attempts");
    }
}

impl Drop for SecretKey {
    fn drop(&mut self) {
        self.sk_seed.zeroize();
        self.o_mat.zeroize();
        self.s_mat.zeroize();
    }
}

/// Constant-time Gaussian elimination over GF(256) on an `M x (M + 1)` augmented matrix.
fn solve_gf256_system(aug: &mut [[u8; O + 1]; M]) -> Option<[u8; O]> {
    let mut ok = 1u8;
    for i in 0..M {
        // Ensure non-zero pivot at (i, i) by conditionally adding lower rows.
        for j in (i + 1)..M {
            let is_zero = if aug[i][i] == 0 { 0xffu8 } else { 0u8 };
            for c in i..=O {
                aug[i][c] ^= aug[j][c] & is_zero;
            }
        }
        let pivot = aug[i][i];
        if pivot == 0 {
            ok = 0;
        }
        let inv = gf256_inv(pivot);
        for c in i..=O {
            aug[i][c] = gf256_mul(aug[i][c], inv);
        }
        for j in (i + 1)..M {
            let factor = aug[j][i];
            for c in i..=O {
                aug[j][c] ^= gf256_mul(aug[i][c], factor);
            }
        }
    }
    if ok == 0 {
        return None;
    }

    // Back-substitution
    let mut x = [0u8; O];
    for i in (0..M).rev() {
        let mut val = aug[i][O];
        for j in (i + 1)..O {
            val ^= gf256_mul(aug[i][j], x[j]);
        }
        x[i] = val;
    }
    Some(x)
}

// --- QuickSilver circuit for UOV public map ---

/// Random linear combination of the `M` components of a UOV target in `GF(2^128)`.
pub struct Combination {
    l: [Poly128; M],
    tables: Vec<[Poly128; 256]>,
}

impl Combination {
    pub fn from_chal2(chal2: &[u8; QS_CHALLENGE_BYTES], dst: &[u8]) -> Self {
        let mut l_bytes = [0u8; M * 16];
        let mut hasher = Shake::new_128();
        hasher.update(chal2);
        hasher.update(dst);
        hasher.finalize_into(&mut l_bytes);

        let mut l = [Poly128::ZERO; M];
        for k in 0..M {
            l[k] = Poly128::from_slice(&l_bytes[k * 16..(k + 1) * 16]);
        }

        let mut tables = vec![[Poly128::ZERO; 256]; M];
        for k in 0..M {
            let t = &mut tables[k];
            for b in 0..8 {
                t[1usize << b] = l[k].mul(embed_gf256(1u8 << b));
            }
            for a in 3..256usize {
                let low_bit = a & a.wrapping_neg();
                if a != low_bit {
                    t[a] = t[a ^ low_bit].add(t[low_bit]);
                }
            }
        }

        Self { l, tables }
    }

    #[inline]
    pub fn coeff(&self, k: usize) -> Poly128 {
        self.l[k]
    }

    #[inline]
    pub fn combine(&self, a: &[u8]) -> Poly128 {
        let mut out = self.tables[0][a[0] as usize];
        for k in 1..M {
            out = out.add(self.tables[k][a[k] as usize]);
        }
        out
    }
}

/// Evaluate `sum_k l[k] * P(s)[k]` on QuickSilver-committed preimage `s`.
pub fn qs_eval_combined_public_map<Q: QsBackend>(
    qs: &Q,
    pk: &PublicKey,
    s: &[Q::Val<1>; N],
    l: &Combination,
) -> Q::Val<2> {
    let expanded = pk.expanded();
    let mut p1_off = 0usize;
    let mut p2_off = PK_P1_BYTES;
    let mut p3_off = PK_P1_BYTES + PK_P2_BYTES;

    let zero_1 = qs.const_val::<1>(Poly128::ZERO);
    let mut y = qs.const_val::<2>(Poly128::ZERO);

    for i in 0..V {
        let mut row = zero_1;
        for j in i..V {
            let c = l.combine(&expanded[p1_off..p1_off + M]);
            row = qs.val_add(row, qs.val_scale(c, s[j]));
            p1_off += M;
        }
        for j in V..N {
            let c = l.combine(&expanded[p2_off..p2_off + M]);
            row = qs.val_add(row, qs.val_scale(c, s[j]));
            p2_off += M;
        }
        let term = qs.mul_val_val::<1, 1, 2>(s[i], row);
        y = qs.val_add(y, term);
    }

    for i in V..N {
        let mut row = zero_1;
        for j in i..N {
            let c = l.combine(&expanded[p3_off..p3_off + M]);
            row = qs.val_add(row, qs.val_scale(c, s[j]));
            p3_off += M;
        }
        let term = qs.mul_val_val::<1, 1, 2>(s[i], row);
        y = qs.val_add(y, term);
    }

    y
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_uov_kat_preimage_matches_pqov() {
        // From ihat_kat.txt test vector 0:
        let sk_bytes: [u8; 32] = [
            0x60, 0x61, 0x62, 0x63, 0x64, 0x65, 0x66, 0x67, 0x68, 0x69, 0x6a, 0x6b, 0x6c, 0x6d,
            0x6e, 0x6f, 0x70, 0x71, 0x72, 0x73, 0x74, 0x75, 0x76, 0x77, 0x78, 0x79, 0x7a, 0x7b,
            0x7c, 0x7d, 0x7e, 0x7f,
        ];
        let commitment: [u8; 45] = [
            0xbd, 0x29, 0xaa, 0x22, 0x3d, 0x17, 0x64, 0x91, 0x3d, 0xaa, 0x1d, 0x0d, 0x7c, 0xe4,
            0x22, 0x30, 0x28, 0xf4, 0xd8, 0xf4, 0x64, 0x6f, 0x64, 0x1e, 0xec, 0xfe, 0x10, 0x28,
            0xc2, 0x1d, 0xc1, 0xa0, 0xbc, 0x07, 0xfc, 0x7e, 0x3f, 0xd6, 0xbf, 0x21, 0x37, 0xec,
            0xa2, 0x07, 0x49,
        ];
        let expected_hex = "ece79aa85500e7d103b9f0001baa584569b514ae575c6ce5958454df9cf43c380e67d62dd0b8f688d081f056e3ec660d3fbf364598f412cdac875ad80627b4701de5301cdeeeaae92f71cfb95f1f3d5eb5de6455d2c1a354a7fac9974d8c5e9def45bde49c4fdd1ea739b41065701807ec1c99071e51c1";

        let sk = SecretKey::from_bytes(&sk_bytes);
        let preimage = sk.derive_preimage(&commitment);
        let got_hex: String = preimage.iter().map(|b| format!("{:02x}", b)).collect();
        assert_eq!(got_hex, expected_hex);
        assert_eq!(sk.expanded_public_key().eval(&preimage), commitment);
    }
}
