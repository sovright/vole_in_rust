//! FAEST v3 KOS VOLE consistency check (`kos_vole_check_sender` and `kos_vole_check_receiver`).

use crate::crt_tables::SECPAR_BYTES;
use crate::gf::{Poly128, UHasher128, UHasher128Key64};
use crate::shake::Shake;

pub const VOLE_CHECK_CHALLENGE_BYTES: usize = 8 * SECPAR_BYTES + 8; // 136
pub const VOLE_CHECK_PROOF_BYTES: usize = 4 * SECPAR_BYTES; // 64

struct KosChallenge {
    matrix: [Poly128; 4],
    keys: [Poly128; 4],
    key_4: u64,
}

impl KosChallenge {
    fn load(sd: &[u8; VOLE_CHECK_CHALLENGE_BYTES]) -> Self {
        let mut matrix = [Poly128::ZERO; 4];
        let mut keys = [Poly128::ZERO; 4];
        for i in 0..4 {
            matrix[i] = Poly128::from_slice(&sd[i * 16..(i + 1) * 16]);
            keys[i] = Poly128::from_slice(&sd[(4 + i) * 16..(5 + i) * 16]);
        }
        let key_4 = u64::from_le_bytes(sd[128..136].try_into().unwrap());
        Self {
            matrix,
            keys,
            key_4,
        }
    }
}

fn combine_hashes(
    chall: &KosChallenge,
    vole_hash_mask: &[[u8; 16]],
    states: &[UHasher128; 4],
    state_4: UHasher128Key64,
) -> [Poly128; 4] {
    let mut h = [Poly128::ZERO; 4];
    for i in 0..3 {
        h[i] = Poly128::from_bytes(&vole_hash_mask[i]).add(states[i + 1].finalize());
    }
    h[3] = Poly128::from_bytes(&vole_hash_mask[3]).add(state_4.finalize());
    let y0 = states[0].finalize();
    for i in 0..4 {
        h[i] = h[i].add(y0.mul(chall.matrix[i]));
    }
    h
}

pub fn kos_vole_check_sender(
    u: &[u8],
    v: &[[u8; 16]],
    u_mask: &[[u8; 16]],
    v_mask: &[[u8; 16]],
    qs_degree: usize,
    challenge: &[u8; VOLE_CHECK_CHALLENGE_BYTES],
    proof_out: &mut [u8; VOLE_CHECK_PROOF_BYTES],
    chal2_hasher: &mut Shake,
) {
    let chall = KosChallenge::load(challenge);
    let n_hash_extra = qs_degree - 1;

    // 1. VOLEHash(u)
    {
        let mut states = [UHasher128::new(); 4];
        let mut state_4 = UHasher128Key64::new();
        for &byte in u {
            for j in 0..4 {
                states[j].update_byte(chall.keys[j], byte);
            }
            state_4.update_byte(chall.key_4, byte);
        }
        for m in &u_mask[..n_hash_extra] {
            let p = Poly128::from_bytes(m);
            for j in 0..4 {
                states[j].update(chall.keys[j], p);
            }
            state_4.update(chall.key_4, p);
        }
        let h = combine_hashes(&chall, &u_mask[n_hash_extra..], &states, state_4);
        for i in 0..4 {
            proof_out[i * 16..(i + 1) * 16].copy_from_slice(&h[i].to_bytes());
        }
        chal2_hasher.update(proof_out);
    }

    // 2. VOLEHash(V)
    {
        let mut states = [UHasher128::new(); 4];
        let mut state_4 = UHasher128Key64::new();
        for row in v {
            let p = Poly128::from_bytes(row);
            for j in 0..4 {
                states[j].update(chall.keys[j], p);
            }
            state_4.update(chall.key_4, p);
        }
        for m in &v_mask[..n_hash_extra] {
            let p = Poly128::from_bytes(m);
            for j in 0..4 {
                states[j].update(chall.keys[j], p);
            }
            state_4.update(chall.key_4, p);
        }
        let h = combine_hashes(&chall, &v_mask[n_hash_extra..], &states, state_4);
        for i in 0..4 {
            chal2_hasher.update(&h[i].to_bytes());
        }
    }
}

pub fn kos_vole_check_receiver(
    delta: &[u8; 16],
    q: &[[u8; 16]],
    q_mask: &[[u8; 16]],
    qs_degree: usize,
    challenge: &[u8; VOLE_CHECK_CHALLENGE_BYTES],
    proof_in: &[u8; VOLE_CHECK_PROOF_BYTES],
    chal2_hasher: &mut Shake,
) {
    let chall = KosChallenge::load(challenge);
    let n_hash_extra = qs_degree - 1;

    chal2_hasher.update(proof_in);

    let mut states = [UHasher128::new(); 4];
    let mut state_4 = UHasher128Key64::new();
    for row in q {
        let p = Poly128::from_bytes(row);
        for j in 0..4 {
            states[j].update(chall.keys[j], p);
        }
        state_4.update(chall.key_4, p);
    }
    for m in &q_mask[..n_hash_extra] {
        let p = Poly128::from_bytes(m);
        for j in 0..4 {
            states[j].update(chall.keys[j], p);
        }
        state_4.update(chall.key_4, p);
    }
    let mut h = combine_hashes(&chall, &q_mask[n_hash_extra..], &states, state_4);
    let delta_p = Poly128::from_bytes(delta);
    for i in 0..4 {
        let u_hash_i = Poly128::from_slice(&proof_in[i * 16..(i + 1) * 16]);
        h[i] = h[i].add(delta_p.mul(u_hash_i));
        chal2_hasher.update(&h[i].to_bytes());
    }
}
