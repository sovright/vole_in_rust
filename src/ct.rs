//! Constant-time helpers.

/// Return all-ones (`u64::MAX`) if `x == 0`, otherwise `0`.
#[inline]
pub fn ct_is_zero_mask(x: u64) -> u64 {
    let x = core::hint::black_box(x);
    ((x | x.wrapping_neg()) >> 63).wrapping_sub(1)
}

/// Return all-ones (`u64::MAX`) if `a == b`, otherwise `0`.
#[inline]
pub fn ct_eq_mask(a: u64, b: u64) -> u64 {
    ct_is_zero_mask(a ^ b)
}

/// Constant-time byte-slice equality.
#[inline]
pub fn ct_eq_bytes(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff = 0u64;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= (x ^ y) as u64;
    }
    ct_is_zero_mask(diff) != 0
}
