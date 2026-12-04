//! FAEST v3 small VOLE (`ConvertToVole` sender and receiver).

use crate::aes_prg::aes_ctr_prg_bytes;

/// Sender side of small VOLE for a single tree of depth `k` (7 or 8).
///
/// - `keys`: `2^k` leaf keys in natural index order `0..(1 << k)`
/// - `col_bytes`: length of each VOLE column in bytes (rounded up to a multiple of 16 for PRG)
/// - `u_first`: `None` for tree `i = 0` (outputs `u` into `c_out`), `Some(u)` for tree `i > 0`
///   (outputs `c_i = u ^ u_i` on the first `correction_bytes`, and `u_i` on the remaining extra bytes)
/// - `v_cols_out`: `k` output columns, each of length `col_bytes`
/// - `c_out`: length `col_bytes`
pub fn vole_sender(
    k: usize,
    keys: &[[u8; 16]],
    iv: &[u8; 16],
    tweak: u32,
    col_bytes: usize,
    correction_bytes: usize,
    u_first: Option<&[u8]>,
    v_cols_out: &mut [Vec<u8>],
    c_out: &mut [u8],
) {
    let n = 1usize << k;
    debug_assert_eq!(keys.len(), n);
    debug_assert_eq!(v_cols_out.len(), k);
    let prg_bytes = (col_bytes + 15) & !15;

    let mut accum = vec![0u8; col_bytes];
    for col in v_cols_out.iter_mut() {
        col.clear();
        col.resize(col_bytes, 0);
    }

    let mut prg_buf = vec![0u8; prg_bytes];
    for x in 0..n {
        aes_ctr_prg_bytes(&keys[x], iv, tweak, &mut prg_buf);
        let r = &prg_buf[..col_bytes];
        for (a, &b) in accum.iter_mut().zip(r.iter()) {
            *a ^= b;
        }
        for bit in 0..k {
            if (x >> bit) & 1 != 0 {
                for (dst, &b) in v_cols_out[bit].iter_mut().zip(r.iter()) {
                    *dst ^= b;
                }
            }
        }
    }

    if let Some(u) = u_first {
        for j in 0..correction_bytes {
            c_out[j] = u[j] ^ accum[j];
        }
        c_out[correction_bytes..col_bytes].copy_from_slice(&accum[correction_bytes..col_bytes]);
    } else {
        c_out[..col_bytes].copy_from_slice(&accum);
    }
}

/// Receiver side of small VOLE for a single tree of depth `k` (7 or 8).
///
/// - `keys`: `2^k` leaf keys in natural index order (`keys[delta_i]` is unused/dummy)
/// - `delta_i`: the unopened leaf index in `0..(1 << k)`
/// - `c_in`: `None` for tree `i = 0`, `Some(c_i)` of length `correction_bytes` for tree `i > 0`
/// - `q_cols_out`: `k` output columns, each of length `col_bytes`
pub fn vole_receiver(
    k: usize,
    keys: &[[u8; 16]],
    iv: &[u8; 16],
    tweak: u32,
    col_bytes: usize,
    correction_bytes: usize,
    c_in: Option<&[u8]>,
    delta_i: usize,
    q_cols_out: &mut [Vec<u8>],
) {
    let n = 1usize << k;
    debug_assert_eq!(keys.len(), n);
    debug_assert_eq!(q_cols_out.len(), k);
    let prg_bytes = (col_bytes + 15) & !15;

    for bit in 0..k {
        q_cols_out[bit].clear();
        q_cols_out[bit].resize(col_bytes, 0);
        if let Some(c) = c_in {
            if (delta_i >> bit) & 1 != 0 {
                q_cols_out[bit][..correction_bytes].copy_from_slice(&c[..correction_bytes]);
            }
        }
    }

    let mut prg_buf = vec![0u8; prg_bytes];
    for x in 0..n {
        if x == delta_i {
            continue;
        }
        aes_ctr_prg_bytes(&keys[x], iv, tweak, &mut prg_buf);
        let r = &prg_buf[..col_bytes];
        let idx = x ^ delta_i;
        for bit in 0..k {
            if (idx >> bit) & 1 != 0 {
                for (dst, &b) in q_cols_out[bit].iter_mut().zip(r.iter()) {
                    *dst ^= b;
                }
            }
        }
    }
}
