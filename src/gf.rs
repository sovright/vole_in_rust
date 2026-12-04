//! Finite field arithmetic: GF(256), GF(2^64), GF(2^128), GF(256) -> GF(2^128) embedding,
//! and FAEST universal hashers.

/// Multiplication in GF(256) = GF(2)[x] / (x^8 + x^4 + x^3 + x + 1) (constant-time).
#[inline]
pub const fn gf256_mul(mut a: u8, b: u8) -> u8 {
    let mut out = 0u8;
    let mut i = 0;
    while i < 8 {
        let mask = ((b >> i) & 1).wrapping_neg();
        out ^= a & mask;
        let hi = (a >> 7).wrapping_neg();
        a = (a << 1) ^ (hi & 0x1b);
        i += 1;
    }
    out
}

/// Inversion in GF(256) (returns 0 for 0, constant-time via a^254).
#[inline]
pub const fn gf256_inv(a: u8) -> u8 {
    let a2 = gf256_mul(a, a);
    let a3 = gf256_mul(a2, a);
    let a6 = gf256_mul(a3, a3);
    let a12 = gf256_mul(a6, a6);
    let a15 = gf256_mul(a12, a3);
    let a30 = gf256_mul(a15, a15);
    let a60 = gf256_mul(a30, a30);
    let a120 = gf256_mul(a60, a60);
    let a126 = gf256_mul(a120, a6);
    let a127 = gf256_mul(a126, a);
    gf256_mul(a127, a127)
}

/// Carry-less multiplication of two 64-bit polynomials -> 128-bit polynomial.
#[inline]
pub fn clmul64(a: u64, b: u64) -> u128 {
    #[cfg(all(target_arch = "aarch64", target_feature = "neon", target_feature = "aes"))]
    {
        unsafe { core::arch::aarch64::vmull_p64(a, b) }
    }
    #[cfg(not(all(target_arch = "aarch64", target_feature = "neon", target_feature = "aes")))]
    {
        clmul64_portable(a, b)
    }
}

#[cfg(not(all(target_arch = "aarch64", target_feature = "neon", target_feature = "aes")))]
#[inline]
fn clmul64_portable(a: u64, b: u64) -> u128 {
    let mut res = 0u128;
    let a = a as u128;
    for i in 0..64 {
        let mask = (((b >> i) & 1) as u128).wrapping_neg();
        res ^= (a << i) & mask;
    }
    res
}

/// Carry-less multiplication of two 128-bit polynomials -> 256-bit polynomial (lo, hi).
#[inline]
pub fn clmul128(a: u128, b: u128) -> (u128, u128) {
    let a0 = a as u64;
    let a1 = (a >> 64) as u64;
    let b0 = b as u64;
    let b1 = (b >> 64) as u64;

    let lo = clmul64(a0, b0);
    let hi = clmul64(a1, b1);
    let mid = clmul64(a0 ^ a1, b0 ^ b1) ^ lo ^ hi;

    (lo ^ (mid << 64), hi ^ (mid >> 64))
}

/// GF(2^128) element with modulus x^128 + x^7 + x^2 + x + 1 (0x87).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Poly128(pub u128);

/// Unreduced product in GF(2)[x] of degree < 256, stored as (lo, hi).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Poly256 {
    pub lo: u128,
    pub hi: u128,
}

impl Poly256 {
    pub const ZERO: Self = Self { lo: 0, hi: 0 };

    #[inline]
    pub const fn from_poly128(x: Poly128) -> Self {
        Self { lo: x.0, hi: 0 }
    }

    #[inline]
    pub const fn add(self, rhs: Self) -> Self {
        Self {
            lo: self.lo ^ rhs.lo,
            hi: self.hi ^ rhs.hi,
        }
    }

    /// Reduce modulo x^128 + x^7 + x^2 + x + 1.
    #[inline]
    pub fn reduce128(self) -> Poly128 {
        // hi * x^128 = hi * (x^7 + x^2 + x + 1)
        // Since deg(hi) < 128, deg(hi * 0x87) < 135.
        let (r_lo, r_hi) = clmul128(self.hi, 0x87);
        // r_hi has degree < 7, so r_hi * 0x87 fits in low 14 bits.
        let r2 = clmul64(r_hi as u64, 0x87);
        Poly128(self.lo ^ r_lo ^ r2)
    }
}

impl Poly128 {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);

    #[inline]
    pub fn from_bytes(b: &[u8; 16]) -> Self {
        Self(u128::from_le_bytes(*b))
    }

    #[inline]
    pub fn from_slice(s: &[u8]) -> Self {
        let mut b = [0u8; 16];
        b.copy_from_slice(&s[..16]);
        Self(u128::from_le_bytes(b))
    }

    #[inline]
    pub fn to_bytes(self) -> [u8; 16] {
        self.0.to_le_bytes()
    }

    #[inline]
    pub const fn from_bit(bit: u8) -> Self {
        Self((bit & 1) as u128)
    }

    #[inline]
    pub const fn add(self, rhs: Self) -> Self {
        Self(self.0 ^ rhs.0)
    }

    #[inline]
    pub fn mul_unreduced(self, rhs: Self) -> Poly256 {
        let (lo, hi) = clmul128(self.0, rhs.0);
        Poly256 { lo, hi }
    }

    #[inline]
    pub fn mul(self, rhs: Self) -> Self {
        self.mul_unreduced(rhs).reduce128()
    }

    /// Multiply by a 64-bit polynomial (in GF(2^128) modulo x^128 + x^7 + x^2 + x + 1).
    #[inline]
    pub fn mul_u64(self, rhs: u64) -> Self {
        let lo = clmul64(self.0 as u64, rhs);
        let hi = clmul64((self.0 >> 64) as u64, rhs);
        let p = Poly256 {
            lo: lo ^ (hi << 64),
            hi: hi >> 64,
        };
        p.reduce128()
    }

    /// Multiply by a 1-bit value (0 or 1, constant-time).
    #[inline]
    pub const fn mul_bit(self, bit: u8) -> Self {
        let mask = ((bit & 1) as u128).wrapping_neg();
        Self(self.0 & mask)
    }
}

/// Embedding basis of GF(256) (AES field) into GF(2^128) from FAEST (`gf8_in_gf128`).
pub const GF8_IN_GF128: [u128; 7] = [
    u128::from_le_bytes([
        0x0d, 0xce, 0x60, 0x55, 0xac, 0xe8, 0x3f, 0xa1, 0x1c, 0x9a, 0x97, 0xa9, 0x55, 0x85, 0x3d,
        0x05,
    ]),
    u128::from_le_bytes([
        0xe1, 0xae, 0x88, 0x34, 0xca, 0x59, 0x77, 0xec, 0x84, 0xbb, 0xbf, 0x9c, 0x43, 0xb7, 0xf4,
        0x4c,
    ]),
    u128::from_le_bytes([
        0xa8, 0x46, 0x39, 0x36, 0xae, 0x02, 0xcf, 0xbf, 0xc6, 0xd2, 0x51, 0x7d, 0x4f, 0x60, 0xad,
        0x35,
    ]),
    u128::from_le_bytes([
        0x49, 0x98, 0x2e, 0x3c, 0x48, 0x30, 0x83, 0x6b, 0xfe, 0x22, 0xa2, 0x40, 0x46, 0x36, 0xcb,
        0x0d,
    ]),
    u128::from_le_bytes([
        0xb4, 0x82, 0x1b, 0x7b, 0x27, 0x49, 0x2b, 0x25, 0xa5, 0xde, 0x88, 0x1a, 0xe1, 0x10, 0x98,
        0x54,
    ]),
    u128::from_le_bytes([
        0x22, 0xff, 0x21, 0x25, 0xef, 0xf2, 0x2b, 0xc7, 0x75, 0x1f, 0x0c, 0x6c, 0x68, 0xa5, 0x81,
        0xd6,
    ]),
    u128::from_le_bytes([
        0xbc, 0xf9, 0x36, 0xe1, 0x94, 0x8e, 0x7a, 0x7a, 0xe0, 0x8f, 0xb7, 0x4f, 0x1a, 0x31, 0x50,
        0x09,
    ]),
];

/// Embed a GF(256) element into GF(2^128) (matches `poly128::from_8_byte`).
#[inline]
pub const fn embed_gf256(a: u8) -> Poly128 {
    let mut out = (a & 1) as u128;
    let mut i = 0;
    while i < 7 {
        let mask = (((a >> (i + 1)) & 1) as u128).wrapping_neg();
        out ^= GF8_IN_GF128[i] & mask;
        i += 1;
    }
    Poly128(out)
}

/// Polynomial universal hasher over GF(2^128) evaluating sum_{i=0}^{n-1} input[i] * key^(n - 1 - i)
/// (Horner's method, matching FAEST's `uhasher_gfsecpar<s128>`).
#[derive(Clone, Copy, Debug)]
pub struct UHasher128 {
    state: Poly128,
}

impl UHasher128 {
    pub const fn new() -> Self {
        Self {
            state: Poly128::ZERO,
        }
    }

    #[inline]
    pub fn update(&mut self, key: Poly128, input: Poly128) {
        self.state = self.state.mul(key).add(input);
    }

    #[inline]
    pub fn update_bit(&mut self, key: Poly128, bit: u8) {
        self.state = self.state.mul(key).add(Poly128::from_bit(bit));
    }

    #[inline]
    pub fn update_byte(&mut self, key: Poly128, byte: u8) {
        for i in 0..8 {
            self.update_bit(key, (byte >> i) & 1);
        }
    }

    #[inline]
    pub const fn finalize(self) -> Poly128 {
        self.state
    }
}

/// Polynomial universal hasher with a 64-bit key over GF(2^128)
/// (matching FAEST's `uhasher_gfsecpar_64<s128>`).
#[derive(Clone, Copy, Debug)]
pub struct UHasher128Key64 {
    state: Poly128,
}

impl UHasher128Key64 {
    pub const fn new() -> Self {
        Self {
            state: Poly128::ZERO,
        }
    }

    #[inline]
    pub fn update(&mut self, key: u64, input: Poly128) {
        self.state = self.state.mul_u64(key).add(input);
    }

    #[inline]
    pub fn update_bit(&mut self, key: u64, bit: u8) {
        self.state = self.state.mul_u64(key).add(Poly128::from_bit(bit));
    }

    #[inline]
    pub fn update_byte(&mut self, key: u64, byte: u8) {
        for i in 0..8 {
            self.update_bit(key, (byte >> i) & 1);
        }
    }

    #[inline]
    pub const fn finalize(self) -> Poly128 {
        self.state
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_gf256_embedding_homomorphism() {
        for a in [0u8, 1, 2, 3, 0x53, 0xca, 0xff] {
            for b in [0u8, 1, 2, 7, 0x89, 0xfe] {
                let prod_gf256 = gf256_mul(a, b);
                let prod_gf128 = embed_gf256(a).mul(embed_gf256(b));
                assert_eq!(embed_gf256(prod_gf256), prod_gf128);
            }
        }
    }

    #[test]
    fn test_gf256_inv() {
        assert_eq!(gf256_inv(0), 0);
        for a in 1..=255u8 {
            assert_eq!(gf256_mul(a, gf256_inv(a)), 1);
        }
    }
}
