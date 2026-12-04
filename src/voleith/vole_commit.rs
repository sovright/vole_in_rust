//! FAEST v3 CRT VOLECommit and VOLEReconstruct (for 128f, supporting up to 32 CRT masks
//! and optional separate CRT label rows).

use crate::aes_prg::aes_ctr_prg_blocks;
use crate::crt_tables::{
    CRT_NUM_MULT, CRT_NUM_MULT_BYTES, DELTA_BITS, F_ROW, G_COL, G_ROW, MAX_K, MIN_K, M_I, M_TREE,
    NUM_MAX_K, SECPAR_BITS, SECPAR_BYTES, TAU, W_CRT_COL, W_CRT_ROW, W_GATE_COL, W_GATE_ROW,
    W_TREE_ROW, W_GRIND,
};
use crate::gf::Poly128;
use crate::shake::Shake;
use crate::voleith::bavc::{
    bavc_commit, bavc_verify, hash_hashed_leaves, parse_delta_indices, vec_k, vec_len,
    LEAF_HASH_LEN, OPEN_SIZE,
};
use crate::voleith::small_vole::{vole_receiver, vole_sender};

/// Parameters of a VOLEitH relation needed by CRT VOLECommit.
#[derive(Clone, Copy, Debug)]
pub struct VoleParams {
    pub witness_bytes: usize,
    pub qs_degree: usize,
    pub reuse_crt_witness: bool,
}

impl VoleParams {
    pub const fn crt_num_mask(&self) -> usize {
        // (qs_degree - 1) masks for QuickSilver + 4 masks for KOS VOLE check
        (self.qs_degree - 1) + 4
    }

    pub const fn crt_label_bytes(&self) -> usize {
        if self.reuse_crt_witness {
            0
        } else {
            SECPAR_BYTES
        }
    }

    pub const fn crt_label_byte_offset(&self) -> usize {
        if self.reuse_crt_witness {
            0
        } else {
            self.witness_bytes
        }
    }

    pub const fn vole_correction_bytes(&self) -> usize {
        self.witness_bytes + self.crt_label_bytes()
    }

    pub const fn vole_correction_rows(&self) -> usize {
        8 * self.vole_correction_bytes()
    }

    pub const fn vole_extra_bytes(&self) -> usize {
        // Each mask uses MAX_K = 8 rows = 1 byte
        self.crt_num_mask()
    }

    pub const fn vole_col_bytes(&self) -> usize {
        self.vole_correction_bytes() + self.vole_extra_bytes()
    }

    #[allow(dead_code)]
    pub const fn vole_rows(&self) -> usize {
        8 * self.vole_col_bytes()
    }

    pub const fn vole_commit_corrections_size(&self) -> usize {
        (TAU - 1) * self.vole_correction_bytes()
    }

    pub const fn vole_commit_cmult_size(&self) -> usize {
        self.crt_num_mask() * CRT_NUM_MULT_BYTES
    }
}

/// Prover state retained from `crt_vole_commit`.
pub struct ProverVoleData {
    pub tree: Vec<[u8; 16]>,
    pub hashed_leaves: Vec<[u8; LEAF_HASH_LEN]>,
    pub u: Vec<u8>,
    pub v: Vec<[u8; 16]>,
    pub u_mask: Vec<[u8; 16]>,
    pub v_mask: Vec<[u8; 16]>,
}

/// Verifier state retained from `crt_vole_reconstruct`.
pub struct VerifierVoleData {
    pub q: Vec<[u8; 16]>,
    pub q_mask: Vec<[u8; 16]>,
}

#[inline]
fn mul_row_120_to_128(row: &[u8; 16], table: &[u128; 120]) -> [u8; 16] {
    let w = u128::from_le_bytes(*row);
    let mut acc = 0u128;
    for j in 0..120 {
        let mask = ((w >> j) & 1).wrapping_neg();
        acc ^= table[j] & mask;
    }
    acc.to_le_bytes()
}

/// CRT-lift a 120-bit row (e.g. `delta` or `u_low[m]`) using `W_CRT`.
#[inline]
pub fn crt_lift_delta(delta: &[u8; 16]) -> [u8; 16] {
    mul_row_120_to_128(delta, &W_CRT_ROW)
}

#[inline]
fn tree_lift_row(row: &[u8; 16]) -> [u8; 16] {
    mul_row_120_to_128(row, &W_TREE_ROW)
}

#[inline]
fn gate_lift_row(row: &[u8; CRT_NUM_MULT_BYTES]) -> [u8; 16] {
    let mut acc = 0u128;
    for e in 0..CRT_NUM_MULT {
        let bit = (row[e / 8] >> (e % 8)) & 1;
        let mask = (bit as u128).wrapping_neg();
        acc ^= W_GATE_ROW[e] & mask;
    }
    acc.to_le_bytes()
}

#[inline]
fn f_lift_row_xor(row_xor_out: &mut [u8; CRT_NUM_MULT_BYTES], row_in: &[u8; 16]) {
    let w = u128::from_le_bytes(*row_in);
    for j in 0..SECPAR_BITS {
        let mask = (((w >> j) & 1) as u8).wrapping_neg();
        let f_row = &F_ROW[j];
        for i in 0..CRT_NUM_MULT_BYTES {
            row_xor_out[i] ^= f_row[i] & mask;
        }
    }
}

#[inline]
fn g_lift_row(row_in: &[u8; 16]) -> [u8; CRT_NUM_MULT_BYTES] {
    let mut out = [0u8; CRT_NUM_MULT_BYTES];
    let w = u128::from_le_bytes(*row_in);
    for j in 0..DELTA_BITS {
        let mask = (((w >> j) & 1) as u8).wrapping_neg();
        let g_row = &G_ROW[j];
        for i in 0..CRT_NUM_MULT_BYTES {
            out[i] ^= g_row[i] & mask;
        }
    }
    out
}

/// Reduce a GF(2)[x] polynomial `p` modulo `m` (degree `deg_m`, where bit `deg_m` of `m` is 1).
#[inline]
fn poly_mod_u64(mut p: u64, m: u64, deg_m: usize) -> u64 {
    for bit in (deg_m..32).rev() {
        if (p >> bit) & 1 != 0 {
            p ^= m << (bit - deg_m);
        }
    }
    p
}

#[inline]
fn extract_bits_u64(src: &[u8], bit_offset: usize, num_bits: usize) -> u64 {
    let mut out = 0u64;
    for i in 0..num_bits {
        let pos = bit_offset + i;
        let b = (src[pos / 8] >> (pos % 8)) & 1;
        out |= (b as u64) << i;
    }
    out
}

#[inline]
fn insert_bits_u64(dst: &mut [u8], bit_offset: usize, num_bits: usize, val: u64) {
    for i in 0..num_bits {
        let pos = bit_offset + i;
        let b = ((val >> i) & 1) as u8;
        dst[pos / 8] |= b << (pos % 8);
    }
}

/// Apply `W_CRT` to the first `correction_bytes` of the 120 columns (in-place).
fn crt_lift_columns(cols: &mut [Vec<u8>], correction_bytes: usize) {
    let mut lifted = vec![vec![0u8; correction_bytes]; DELTA_BITS];
    for c in 0..DELTA_BITS {
        let mut mask = W_CRT_COL[c];
        let dst = &mut lifted[c];
        while mask != 0 {
            let j = mask.trailing_zeros() as usize;
            mask &= mask - 1;
            let src = &cols[j][..correction_bytes];
            for (d, &s) in dst.iter_mut().zip(src.iter()) {
                *d ^= s;
            }
        }
    }
    for c in 0..DELTA_BITS {
        cols[c][..correction_bytes].copy_from_slice(&lifted[c]);
    }
}

/// Transpose 120 columns of `col_bytes` bytes into `8 * col_bytes` rows of 16 bytes
/// (columns 120..128 are zero).
fn transpose_columns_to_rows(cols: &[Vec<u8>], col_bytes: usize) -> Vec<[u8; 16]> {
    let n_rows = 8 * col_bytes;
    let mut rows = vec![[0u8; 16]; n_rows];
    for c in 0..DELTA_BITS {
        let col_byte = c / 8;
        let col_bit = 1u8 << (c % 8);
        let col_data = &cols[c];
        for (byte_idx, &b) in col_data[..col_bytes].iter().enumerate() {
            if b == 0 {
                continue;
            }
            let base_row = 8 * byte_idx;
            for bit in 0..8 {
                if (b >> bit) & 1 != 0 {
                    rows[base_row + bit][col_byte] |= col_bit;
                }
            }
        }
    }
    rows
}

/// Compute `G * label_rows(vq_columns)` and hash each gate column with SHAKE128(..., 5).
fn lift_and_hash_vq(
    iv: &[u8; 16],
    cols: &[Vec<u8>],
    label_byte_offset: usize,
    u_label: Option<&[u8; 16]>,
) -> ([u32; CRT_NUM_MULT], Option<[u32; CRT_NUM_MULT]>) {
    // Gather the 120 label-row columns as u128.
    let mut label_cols = [0u128; DELTA_BITS];
    for j in 0..DELTA_BITS {
        let slice = &cols[j][label_byte_offset..label_byte_offset + 16];
        label_cols[j] = u128::from_le_bytes(slice.try_into().unwrap());
    }

    let mut base_hasher = Shake::new_128();
    base_hasher.update(iv);

    let u_label_u128 = u_label.map(|b| u128::from_le_bytes(*b));
    let mut hashes_0 = [0u32; CRT_NUM_MULT];
    let mut hashes_1 = u_label.map(|_| [0u32; CRT_NUM_MULT]);

    for e in 0..CRT_NUM_MULT {
        let mut mask = G_COL[e];
        let mut l0 = 0u128;
        while mask != 0 {
            let j = mask.trailing_zeros() as usize;
            mask &= mask - 1;
            l0 ^= label_cols[j];
        }

        let mut h0 = base_hasher.clone();
        h0.update(&(e as u32).to_le_bytes());
        h0.update(&l0.to_le_bytes());
        h0.update_byte(5);
        let d0: [u8; 4] = h0.finalize_array();
        hashes_0[e] = u32::from_le_bytes(d0);

        if let (Some(u_lbl), Some(ref mut h1_arr)) = (u_label_u128, &mut hashes_1) {
            let l1 = l0 ^ u_lbl;
            let mut h1 = base_hasher.clone();
            h1.update(&(e as u32).to_le_bytes());
            h1.update(&l1.to_le_bytes());
            h1.update_byte(5);
            let d1: [u8; 4] = h1.finalize_array();
            h1_arr[e] = u32::from_le_bytes(d1);
        }
    }

    (hashes_0, hashes_1)
}

fn compute_r_tilde(vq: &[[u8; 16]], params: VoleParams) -> Vec<[u8; 16]> {
    let n_mask = params.crt_num_mask();
    let mut r_tilde = vec![[0u8; 16]; n_mask];
    let mut src_idx = params.vole_correction_rows();

    for m in 0..n_mask {
        let mut bit_offset = 0usize;
        for i in 0..TAU {
            let k = if i < NUM_MAX_K { MAX_K } else { MIN_K };
            let mut acc = 0u64;
            for t in 0..k {
                let bits = extract_bits_u64(&vq[src_idx + t], bit_offset, k);
                acc ^= bits << t;
            }
            let rem = poly_mod_u64(acc, M_I[i], k);
            insert_bits_u64(&mut r_tilde[m], bit_offset, k, rem);
            bit_offset += k;
        }
        src_idx += MAX_K;
    }
    r_tilde
}

fn compute_u_mask(
    seed: &[u8; 16],
    iv: &[u8; 16],
    u: &[u8],
    u_extra: &[u8],
    params: VoleParams,
) -> Vec<[u8; 16]> {
    let n_mask = params.crt_num_mask();
    let extra_bytes = params.vole_extra_bytes();
    let corr_bytes = params.vole_correction_bytes();

    // 1. Extract u_low
    let mut u_low = vec![[0u8; 16]; n_mask];
    let mut dst_offset = 0usize;
    for i in 0..TAU {
        let src = if i == 0 {
            &u[corr_bytes..corr_bytes + extra_bytes]
        } else {
            &u_extra[(i - 1) * extra_bytes..i * extra_bytes]
        };
        let k = vec_k(i);
        for m in 0..n_mask {
            let bits = extract_bits_u64(src, m * MAX_K, k);
            insert_bits_u64(&mut u_low[m], dst_offset, k, bits);
        }
        dst_offset += k;
    }

    // 2. Apply W_crt to u_low
    let mut u_mask = vec![[0u8; 16]; n_mask];
    for m in 0..n_mask {
        u_mask[m] = crt_lift_delta(&u_low[m]);
    }

    // 3. Generate u_hi and XOR M_tree * u_hi into u_mask
    let tweak = (1u32 << 31) - 1;
    let num_prg_blocks = (W_GRIND * n_mask + 127) / 128;
    let mut prg_blocks = vec![[0u8; 16]; num_prg_blocks];
    aes_ctr_prg_blocks(seed, iv, tweak, 0, &mut prg_blocks);
    let prg_bytes: Vec<u8> = prg_blocks.iter().flat_map(|b| b.iter().copied()).collect();

    let m_tree = Poly128::from_bytes(&M_TREE);
    for m in 0..n_mask {
        // W_GRIND == 8, so u_hi_m is just prg_bytes[m]
        let u_hi_m = prg_bytes[m] as u64;
        let prod = m_tree.mul_u64(u_hi_m).to_bytes();
        for b in 0..16 {
            u_mask[m][b] ^= prod[b];
        }
    }

    u_mask
}

/// Prover CRT VOLECommit.
///
/// Writes:
/// - `commitment`: `(TAU - 1) * vole_correction_bytes` bytes
/// - `check`: 32 bytes (`com`)
/// - `c_mult`: `crt_num_mask * 39` bytes
pub fn crt_vole_commit(
    seed: &[u8; 16],
    iv: &[u8; 16],
    params: VoleParams,
    commitment: &mut [u8],
    check: &mut [u8; 32],
    c_mult: &mut [u8],
) -> ProverVoleData {
    let n_mask = params.crt_num_mask();
    assert!(n_mask <= 32);
    let col_bytes = params.vole_col_bytes();
    let corr_bytes = params.vole_correction_bytes();
    let extra_bytes = params.vole_extra_bytes();

    let (tree, leaves, hashed_leaves) = bavc_commit(seed, iv);
    *check = hash_hashed_leaves(&hashed_leaves);

    let mut u = vec![0u8; col_bytes];
    let mut u_extra = vec![0u8; (TAU - 1) * extra_bytes];
    let mut v_cols = vec![Vec::new(); DELTA_BITS];

    let mut leaf_off = 0usize;
    let mut col_off = 0usize;
    let mut corr_buf = vec![0u8; col_bytes];

    for i in 0..TAU {
        let k = vec_k(i);
        let len = vec_len(i);
        let tweak = (1u32 << 31) + (i as u32);
        if i == 0 {
            vole_sender(
                k,
                &leaves[leaf_off..leaf_off + len],
                iv,
                tweak,
                col_bytes,
                corr_bytes,
                None,
                &mut v_cols[col_off..col_off + k],
                &mut u,
            );
        } else {
            vole_sender(
                k,
                &leaves[leaf_off..leaf_off + len],
                iv,
                tweak,
                col_bytes,
                corr_bytes,
                Some(&u),
                &mut v_cols[col_off..col_off + k],
                &mut corr_buf,
            );
            commitment[(i - 1) * corr_bytes..i * corr_bytes]
                .copy_from_slice(&corr_buf[..corr_bytes]);
            u_extra[(i - 1) * extra_bytes..i * extra_bytes]
                .copy_from_slice(&corr_buf[corr_bytes..col_bytes]);
        }
        leaf_off += len;
        col_off += k;
    }

    let label_off = params.crt_label_byte_offset();
    let u_label: [u8; 16] = u[label_off..label_off + 16].try_into().unwrap();
    let (hashes_0, hashes_1_opt) = lift_and_hash_vq(iv, &v_cols, label_off, Some(&u_label));
    let hashes_1 = hashes_1_opt.unwrap();

    // Lift only the corrected rows of V
    crt_lift_columns(&mut v_cols, corr_bytes);
    let v = transpose_columns_to_rows(&v_cols, col_bytes);

    let u_mask = compute_u_mask(seed, iv, &u, &u_extra, params);

    // v_mask = W_tree * r_tilde ^ W_gate * hashes_0
    let r_tilde = compute_r_tilde(&v, params);
    let mut v_mask = vec![[0u8; 16]; n_mask];
    for m in 0..n_mask {
        v_mask[m] = tree_lift_row(&r_tilde[m]);
    }

    // gate_lift(hashes_0) and transpose
    let mut lifted_v_tilde = [0u32; SECPAR_BITS];
    for k in 0..SECPAR_BITS {
        let mut acc = 0u32;
        for w in 0..5 {
            let mut word = W_GATE_COL[k][w];
            while word != 0 {
                let bit = word.trailing_zeros() as usize;
                word &= word - 1;
                let e = 64 * w + bit;
                acc ^= hashes_0[e];
            }
        }
        lifted_v_tilde[k] = acc;
    }
    for m in 0..n_mask {
        let mut blk = [0u8; 16];
        for k in 0..SECPAR_BITS {
            let b = ((lifted_v_tilde[k] >> m) & 1) as u8;
            blk[k / 8] |= b << (k % 8);
        }
        for i in 0..16 {
            v_mask[m][i] ^= blk[i];
        }
    }

    // c_mult[m] = transpose(hashes_1 ^ hashes_0)[m] ^ F * u_mask[m]
    for m in 0..n_mask {
        let mut row_m = [0u8; CRT_NUM_MULT_BYTES];
        for e in 0..CRT_NUM_MULT {
            let bit = (((hashes_1[e] ^ hashes_0[e]) >> m) & 1) as u8;
            row_m[e / 8] |= bit << (e % 8);
        }
        f_lift_row_xor(&mut row_m, &u_mask[m]);
        c_mult[m * CRT_NUM_MULT_BYTES..(m + 1) * CRT_NUM_MULT_BYTES].copy_from_slice(&row_m);
    }

    ProverVoleData {
        tree,
        hashed_leaves,
        u,
        v,
        u_mask,
        v_mask,
    }
}

/// Verifier CRT VOLEReconstruct.
pub fn crt_vole_reconstruct(
    iv: &[u8; 16],
    params: VoleParams,
    delta: &[u8; 16],
    commitment: &[u8],
    opening: &[u8; OPEN_SIZE],
    check: &mut [u8; 32],
    c_mult: &[u8],
) -> Option<VerifierVoleData> {
    let n_mask = params.crt_num_mask();
    let col_bytes = params.vole_col_bytes();
    let corr_bytes = params.vole_correction_bytes();

    let (leaves, hashed_leaves) = bavc_verify(iv, opening, delta)?;
    *check = hash_hashed_leaves(&hashed_leaves);

    let delta_parsed = parse_delta_indices(delta);
    let mut q_cols = vec![Vec::new(); DELTA_BITS];

    let mut leaf_off = 0usize;
    let mut col_off = 0usize;
    for i in 0..TAU {
        let k = vec_k(i);
        let len = vec_len(i);
        let tweak = (1u32 << 31) + (i as u32);
        let c_in = if i == 0 {
            None
        } else {
            Some(&commitment[(i - 1) * corr_bytes..i * corr_bytes])
        };
        vole_receiver(
            k,
            &leaves[leaf_off..leaf_off + len],
            iv,
            tweak,
            col_bytes,
            corr_bytes,
            c_in,
            delta_parsed[i],
            &mut q_cols[col_off..col_off + k],
        );
        leaf_off += len;
        col_off += k;
    }

    let label_off = params.crt_label_byte_offset();
    let (hashes, _) = lift_and_hash_vq(iv, &q_cols, label_off, None);

    crt_lift_columns(&mut q_cols, corr_bytes);
    let q = transpose_columns_to_rows(&q_cols, col_bytes);

    let r_tilde = compute_r_tilde(&q, params);
    let mut q_mask = vec![[0u8; 16]; n_mask];
    for m in 0..n_mask {
        q_mask[m] = tree_lift_row(&r_tilde[m]);
    }

    // compute_q_gate
    let gamma = g_lift_row(delta);
    for m in 0..n_mask {
        let mut row_m = [0u8; CRT_NUM_MULT_BYTES];
        for e in 0..CRT_NUM_MULT {
            let bit = ((hashes[e] >> m) & 1) as u8;
            row_m[e / 8] |= bit << (e % 8);
        }
        let cm = &c_mult[m * CRT_NUM_MULT_BYTES..(m + 1) * CRT_NUM_MULT_BYTES];
        for i in 0..CRT_NUM_MULT_BYTES {
            row_m[i] ^= gamma[i] & cm[i];
        }
        let gate_m = gate_lift_row(&row_m);
        for i in 0..16 {
            q_mask[m][i] ^= gate_m[i];
        }
    }

    Some(VerifierVoleData { q, q_mask })
}
