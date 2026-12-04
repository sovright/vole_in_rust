//! Keccak-p[800, 12] permutation and segmented QuickSilver circuit,
//! matching `vole-mole/src/keccak/{tables,circuit,segmented}.hpp` and `keccak.cpp`.

use crate::gf::embed_gf256;
use crate::voleith::quicksilver::QsBackend;

pub const KP800_STATE_BYTES: usize = 100;
pub const KP800_STATE_BITS: usize = 8 * KP800_STATE_BYTES; // 800
pub const KP800_ROUNDS: usize = 12;

pub type Kp800State = [u8; KP800_STATE_BYTES];

const KECCAK_W: usize = 32;
const KECCAK_L: usize = 5;

const fn keccak_rc_bit(t: usize) -> u32 {
    if t % 255 == 0 {
        return 1;
    }
    let mut r = 1u32;
    let mut i = 1;
    while i <= t % 255 {
        r <<= 1;
        let r8 = (r >> 8) & 1;
        r ^= r8 | (r8 << 4) | (r8 << 5) | (r8 << 6);
        r &= 0xff;
        i += 1;
    }
    r & 1
}

const fn keccak_round_constant(ir: usize) -> u32 {
    let mut rc = 0u32;
    let mut j = 0;
    while j <= KECCAK_L {
        rc |= keccak_rc_bit(j + 7 * ir) << ((1u32 << j) - 1);
        j += 1;
    }
    rc
}

pub const KP800_RC: [u32; KP800_ROUNDS] = {
    let mut out = [0u32; KP800_ROUNDS];
    let mut i = 0;
    while i < KP800_ROUNDS {
        out[i] = keccak_round_constant(12 + 2 * KECCAK_L - 12 + i);
        i += 1;
    }
    out
};

pub const KECCAK_RHO: [[usize; 5]; 5] = {
    let mut out = [[0usize; 5]; 5];
    let mut x = 1usize;
    let mut y = 0usize;
    let mut t = 0usize;
    while t < 24 {
        out[x][y] = ((t + 1) * (t + 2) / 2) % KECCAK_W;
        let nx = y;
        let ny = (2 * x + 3 * y) % 5;
        x = nx;
        y = ny;
        t += 1;
    }
    out
};

/// Bit i is coefficient of X^i of (1 + X^2 + X^3)^{-1} mod (X^5 + 1) = 1 + X + X^4.
const KECCAK_THETA_INV_Q: u8 = 0b10011;

#[inline]
const fn keccak_bit_index(x: usize, y: usize, z: usize) -> usize {
    KECCAK_W * (5 * y + x) + z
}

fn round800(a: &mut [u32; 25], rc: u32) {
    let mut c = [0u32; 5];
    let mut d = [0u32; 5];
    for x in 0..5 {
        c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
    }
    for x in 0..5 {
        d[x] = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
    }
    for i in 0..25 {
        a[i] ^= d[i % 5];
    }

    let mut b = [0u32; 25];
    for x in 0..5 {
        for y in 0..5 {
            let sx = (x + 3 * y) % 5;
            let sy = x;
            b[x + 5 * y] = a[sx + 5 * sy].rotate_left(KECCAK_RHO[sx][sy] as u32);
        }
    }

    for y in 0..5 {
        for x in 0..5 {
            a[x + 5 * y] = b[x + 5 * y] ^ (!b[(x + 1) % 5 + 5 * y] & b[(x + 2) % 5 + 5 * y]);
        }
    }

    a[0] ^= rc;
}

/// Apply rounds `[first_round, first_round + num_rounds)` of Keccak-p[800, 12] to `state` in place.
pub fn keccak_p800_rounds(state: &mut Kp800State, first_round: usize, num_rounds: usize) {
    assert!(
        first_round <= KP800_ROUNDS && num_rounds <= KP800_ROUNDS - first_round,
        "Keccak-p[800]: round range is out of bounds"
    );

    let mut lanes = [0u32; 25];
    for i in 0..25 {
        lanes[i] = u32::from_le_bytes(state[4 * i..4 * i + 4].try_into().unwrap());
    }

    for r in first_round..(first_round + num_rounds) {
        round800(&mut lanes, KP800_RC[r]);
    }

    for i in 0..25 {
        state[4 * i..4 * i + 4].copy_from_slice(&lanes[i].to_le_bytes());
    }
}

/// Apply Keccak-p[800, 12] to `state`.
pub fn keccak_p800(mut state: Kp800State) -> Kp800State {
    keccak_p800_rounds(&mut state, 0, KP800_ROUNDS);
    state
}

// --- Segmented QuickSilver arithmetization of Keccak-p[800, 12] ---

/// Default layout: segments `{3, 2}` (s5) and `{2, 2}` (s9), followed by 3 final rounds.
/// Degree of segment constraints: max(2^3, 3^2) = 9. Output degree: 2^3 = 8.
pub const NUM_COMMITTED_STATES: usize = 2;
pub const COMMITTED_STATES_BYTES: usize = NUM_COMMITTED_STATES * KP800_STATE_BYTES; // 200
pub const OUTPUT_DEGREE: usize = 8;
pub const KECCAK_QS_DEGREE: usize = 9;

/// Compute the committed intermediate states `s5` and `s9` starting from `state`.
pub fn encode_committed_states(out: &mut [u8], mut state: Kp800State) {
    debug_assert_eq!(out.len(), COMMITTED_STATES_BYTES);
    // Segment 0: rounds 0..5 -> s5
    keccak_p800_rounds(&mut state, 0, 5);
    out[0..KP800_STATE_BYTES].copy_from_slice(&state);
    // Segment 1: rounds 5..9 -> s9
    keccak_p800_rounds(&mut state, 5, 4);
    out[KP800_STATE_BYTES..2 * KP800_STATE_BYTES].copy_from_slice(&state);
}

pub type InputMap = [i32; KP800_STATE_BYTES];

pub fn qs_input<Q: QsBackend>(
    qs: &Q,
    public_state: &Kp800State,
    map: &InputMap,
) -> Vec<Q::Bit<1>> {
    let mut state = Vec::with_capacity(KP800_STATE_BITS);
    for i in 0..KP800_STATE_BITS {
        let witness_byte = map[i / 8];
        if witness_byte >= 0 {
            state.push(qs.get_witness_bit(8 * (witness_byte as usize) + (i % 8)));
        } else {
            state.push(qs.const_bit::<1>((public_state[i / 8] >> (i % 8)) & 1));
        }
    }
    state
}

fn qs_theta_rho_pi<Q: QsBackend, const D: usize>(qs: &Q, a: &[Q::Bit<D>]) -> Vec<Q::Bit<D>> {
    let w = KECCAK_W;
    let mut c = Vec::with_capacity(5 * w);
    for x in 0..5 {
        for z in 0..w {
            let mut acc = a[keccak_bit_index(x, 0, z)];
            for y in 1..5 {
                acc = qs.bit_add(acc, a[keccak_bit_index(x, y, z)]);
            }
            c.push(acc);
        }
    }
    let mut d = Vec::with_capacity(5 * w);
    for x in 0..5 {
        for z in 0..w {
            let v = qs.bit_add(
                c[w * ((x + 4) % 5) + z],
                c[w * ((x + 1) % 5) + (z + w - 1) % w],
            );
            d.push(v);
        }
    }
    let mut b = Vec::with_capacity(KP800_STATE_BITS);
    for i in 0..KP800_STATE_BITS {
        let lane = i / w;
        let z = i % w;
        let x = lane % 5;
        let y = lane / 5;
        let sx = (x + 3 * y) % 5;
        let sy = x;
        let sz = (z + w - KECCAK_RHO[sx][sy]) % w;
        b.push(qs.bit_add(a[keccak_bit_index(sx, sy, sz)], d[w * sx + sz]));
    }
    b
}

fn qs_theta_rho_pi_inverse<Q: QsBackend, const D: usize>(
    qs: &Q,
    b: &[Q::Bit<D>],
) -> Vec<Q::Bit<D>> {
    let w = KECCAK_W;
    let mut a = Vec::with_capacity(KP800_STATE_BITS);
    for i in 0..KP800_STATE_BITS {
        let lane = i / w;
        let sz = i % w;
        let sx = lane % 5;
        let sy = lane / 5;
        let x = sy;
        let y = (2 * (sx + 5 - sy)) % 5;
        let z = (sz + KECCAK_RHO[sx][sy]) % w;
        a.push(b[keccak_bit_index(x, y, z)]);
    }

    let mut c = Vec::with_capacity(5 * w);
    for x in 0..5 {
        for z in 0..w {
            let mut acc = a[keccak_bit_index(x, 0, z)];
            for y in 1..5 {
                acc = qs.bit_add(acc, a[keccak_bit_index(x, y, z)]);
            }
            c.push(acc);
        }
    }

    let mut p = c.clone();
    let mut s = 1usize;
    while s < w {
        let mut next = Vec::with_capacity(5 * w);
        for x in 0..5 {
            for z in 0..w {
                let t1 = p[w * x + z];
                let t2 = p[w * ((x + 5 - s % 5) % 5) + z];
                let t3 = p[w * ((x + s) % 5) + (z + w - s) % w];
                next.push(qs.bit_add(qs.bit_add(t1, t2), t3));
            }
        }
        p = next;
        s *= 2;
    }

    let mut d = Vec::with_capacity(5 * w);
    for x in 0..5 {
        for z in 0..w {
            let mut acc = c[w * x + z];
            for i in 0..5 {
                if (KECCAK_THETA_INV_Q >> i) & 1 != 0 {
                    acc = qs.bit_add(acc, p[w * ((x + i) % 5) + z]);
                }
            }
            d.push(acc);
        }
    }

    for i in 0..KP800_STATE_BITS {
        let lane = i / w;
        let z = i % w;
        let x = lane % 5;
        a[i] = qs.bit_add(a[i], d[w * x + z]);
    }
    a
}

fn qs_keccak_round<Q: QsBackend, const D: usize, const D2: usize>(
    qs: &Q,
    input: &[Q::Bit<D>],
    round: usize,
    num_out_bits: usize,
) -> Vec<Q::Bit<D2>> {
    debug_assert_eq!(2 * D, D2);
    let w = KECCAK_W;
    let b = qs_theta_rho_pi(qs, input);
    let mut out = Vec::with_capacity(num_out_bits);
    for i in 0..num_out_bits {
        let lane = i / w;
        let z = i % w;
        let x = lane % 5;
        let y = lane / 5;
        let a_bit = b[i];
        let b_bit = b[keccak_bit_index((x + 1) % 5, y, z)];
        let c_bit = b[keccak_bit_index((x + 2) % 5, y, z)];
        // a ^ (~b & c) = a + (b + 1) * c
        let b_plus_1 = qs.bit_add_const(b_bit, 1);
        let prod = qs.mul_bit_bit::<D, D, D2>(b_plus_1, c_bit);
        let a_lifted = qs.bit_lift::<D, D2>(a_bit);
        out.push(qs.bit_add(a_lifted, prod));
    }

    let rc = KP800_RC[round];
    for z in 0..w.min(num_out_bits) {
        if (rc >> z) & 1 != 0 {
            let idx = keccak_bit_index(0, 0, z);
            out[idx] = qs.bit_add_const(out[idx], 1);
        }
    }
    out
}

fn qs_iota_chi_inverse<Q: QsBackend, const D: usize, const D2: usize, const D3: usize>(
    qs: &Q,
    input: &[Q::Bit<D>],
    round: usize,
) -> Vec<Q::Bit<D3>> {
    debug_assert_eq!(2 * D, D2);
    debug_assert_eq!(3 * D, D3);
    let w = KECCAK_W;
    let mut a = input.to_vec();
    let rc = KP800_RC[round];
    for z in 0..w {
        if (rc >> z) & 1 != 0 {
            let idx = keccak_bit_index(0, 0, z);
            a[idx] = qs.bit_add_const(a[idx], 1);
        }
    }

    let mut b = Vec::with_capacity(KP800_STATE_BITS);
    for y in 0..5 {
        for x in 0..5 {
            for z in 0..w {
                let b0 = a[keccak_bit_index(x, y, z)];
                let b1 = a[keccak_bit_index((x + 1) % 5, y, z)];
                let b2 = a[keccak_bit_index((x + 2) % 5, y, z)];
                let b3 = a[keccak_bit_index((x + 3) % 5, y, z)];
                let b4 = a[keccak_bit_index((x + 4) % 5, y, z)];

                // b0 + (b1 + 1) * (b2 + (b3 + 1) * b4)
                let inner = qs.bit_add(
                    qs.bit_lift::<D, D2>(b2),
                    qs.mul_bit_bit::<D, D, D2>(qs.bit_add_const(b3, 1), b4),
                );
                let outer = qs.mul_bit_bit::<D, D2, D3>(qs.bit_add_const(b1, 1), inner);
                b.push(qs.bit_add(qs.bit_lift::<D, D3>(b0), outer));
            }
        }
    }
    b
}

/// Evaluate Keccak-p[800, 12] in QuickSilver with committed states `s5` and `s9` starting at
/// witness byte offset `wit_off_states`, returning the first `num_out_bits` output bits of degree 8.
pub fn qs_keccak<Q: QsBackend>(
    qs: &mut Q,
    s0: Vec<Q::Bit<1>>,
    wit_off_states: usize,
    num_out_bits: usize,
) -> Vec<Q::Bit<OUTPUT_DEGREE>> {
    // Segment 0: 3 forward from s0, 2 backward from s5 (degree 9)
    let mut s5 = Vec::with_capacity(KP800_STATE_BITS);
    for i in 0..KP800_STATE_BITS {
        s5.push(qs.get_witness_bit(8 * wit_off_states + i));
    }
    {
        let r1 = qs_keccak_round::<Q, 1, 2>(qs, &s0, 0, KP800_STATE_BITS);
        let r2 = qs_keccak_round::<Q, 2, 4>(qs, &r1, 1, KP800_STATE_BITS);
        let r3 = qs_keccak_round::<Q, 4, 8>(qs, &r2, 2, KP800_STATE_BITS);
        let fwd_lin = qs_theta_rho_pi(qs, &r3);

        let b1 = qs_iota_chi_inverse::<Q, 1, 2, 3>(qs, &s5, 4);
        let b1_lin = qs_theta_rho_pi_inverse(qs, &b1);
        let b2 = qs_iota_chi_inverse::<Q, 3, 6, 9>(qs, &b1_lin, 3);

        for i in 0..KP800_STATE_BITS {
            let diff = qs.bit_add(qs.bit_lift::<8, 9>(fwd_lin[i]), b2[i]);
            let v = qs.bit_to_val(diff);
            qs.add_constraint(v);
        }
    }

    // Segment 1: 2 forward from s5, 2 backward from s9 (degree 9)
    let mut s9 = Vec::with_capacity(KP800_STATE_BITS);
    for i in 0..KP800_STATE_BITS {
        s9.push(qs.get_witness_bit(8 * (wit_off_states + KP800_STATE_BYTES) + i));
    }
    {
        let r1 = qs_keccak_round::<Q, 1, 2>(qs, &s5, 5, KP800_STATE_BITS);
        let r2 = qs_keccak_round::<Q, 2, 4>(qs, &r1, 6, KP800_STATE_BITS);
        let fwd_lin = qs_theta_rho_pi(qs, &r2);

        let b1 = qs_iota_chi_inverse::<Q, 1, 2, 3>(qs, &s9, 8);
        let b1_lin = qs_theta_rho_pi_inverse(qs, &b1);
        let b2 = qs_iota_chi_inverse::<Q, 3, 6, 9>(qs, &b1_lin, 7);

        for i in 0..KP800_STATE_BITS {
            let diff = qs.bit_add(qs.bit_lift::<4, 9>(fwd_lin[i]), b2[i]);
            let v = qs.bit_to_val(diff);
            qs.add_constraint(v);
        }
    }

    // Final segment: 3 forward from s9 -> out (degree 8)
    let r1 = qs_keccak_round::<Q, 1, 2>(qs, &s9, 9, KP800_STATE_BITS);
    let r2 = qs_keccak_round::<Q, 2, 4>(qs, &r1, 10, KP800_STATE_BITS);
    qs_keccak_round::<Q, 4, 8>(qs, &r2, 11, num_out_bits)
}

/// Combine bits `8*k .. 8*k + 8` of a committed Keccak state into a GF(256) subfield element of GF(2^128).
pub fn qs_byte<Q: QsBackend, const D: usize>(qs: &Q, state: &[Q::Bit<D>], k: usize) -> Q::Val<D> {
    let mut out = qs.bit_to_val(state[8 * k]);
    for j in 1..8 {
        let b = qs.bit_to_val(state[8 * k + j]);
        let scaled = qs.val_scale(embed_gf256(1u8 << j), b);
        out = qs.val_add(out, scaled);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_kp800_constants() {
        assert_eq!(KP800_RC[0], 0x80008009);
        assert_eq!(KP800_RC[11], 0x00008080);
        assert_eq!(KECCAK_RHO[1][0], 1);
        assert_eq!(KECCAK_RHO[0][2], 3);
        assert_eq!(KECCAK_RHO[1][1], 44 % 32);
    }
}
