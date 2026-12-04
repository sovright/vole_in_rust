//! FAEST v3 QuickSilver zero-knowledge proof backend (Prover and Verifier),
//! supporting generic circuit evaluation over committed bits (`QsBit`) and GF(2^128) elements (`QsVal`).

use crate::crt_tables::SECPAR_BYTES;
use crate::gf::{embed_gf256, Poly128, UHasher128, UHasher128Key64};

/// Size of `chal2` for QuickSilver (secpar = 128): 3 * 16 + 8 = 56 bytes.
pub const QS_CHALLENGE_BYTES: usize = 3 * SECPAR_BYTES + 8;
pub const QS_CHECK_BYTES: usize = SECPAR_BYTES;

/// Trait unifying QuickSilver Prover and Verifier so circuits are written once.
pub trait QsBackend {
    type Bit<const D: usize>: Copy;
    type Val<const D: usize>: Copy;

    fn max_degree(&self) -> usize;

    fn get_witness_bit(&self, bit_index: usize) -> Self::Bit<1>;

    fn const_bit<const D: usize>(&self, bit: u8) -> Self::Bit<D>;
    fn const_val<const D: usize>(&self, val: Poly128) -> Self::Val<D>;

    fn bit_to_val<const D: usize>(&self, x: Self::Bit<D>) -> Self::Val<D>;

    fn bit_add<const D: usize>(&self, a: Self::Bit<D>, b: Self::Bit<D>) -> Self::Bit<D>;
    fn bit_add_const<const D: usize>(&self, a: Self::Bit<D>, bit: u8) -> Self::Bit<D>;
    fn bit_lift<const D1: usize, const D2: usize>(&self, a: Self::Bit<D1>) -> Self::Bit<D2>;

    fn val_add<const D: usize>(&self, a: Self::Val<D>, b: Self::Val<D>) -> Self::Val<D>;
    fn val_add_const<const D: usize>(&self, a: Self::Val<D>, c: Poly128) -> Self::Val<D>;
    fn val_scale<const D: usize>(&self, c: Poly128, a: Self::Val<D>) -> Self::Val<D>;
    fn val_lift<const D1: usize, const D2: usize>(&self, a: Self::Val<D1>) -> Self::Val<D2>;

    /// Product of two committed bits of degrees `D1` and `D2` -> degree `D_OUT = D1 + D2`.
    fn mul_bit_bit<const D1: usize, const D2: usize, const D_OUT: usize>(
        &self,
        a: Self::Bit<D1>,
        b: Self::Bit<D2>,
    ) -> Self::Bit<D_OUT>;

    /// Product of a committed bit (degree `D1`) and a committed GF(2^128) element (degree `D2`) -> degree `D_OUT = D1 + D2`.
    fn mul_bit_val<const D1: usize, const D2: usize, const D_OUT: usize>(
        &self,
        a: Self::Bit<D1>,
        b: Self::Val<D2>,
    ) -> Self::Val<D_OUT>;

    /// Product of two committed GF(2^128) elements of degrees `D1` and `D2` -> degree `D_OUT = D1 + D2`.
    fn mul_val_val<const D1: usize, const D2: usize, const D_OUT: usize>(
        &self,
        a: Self::Val<D1>,
        b: Self::Val<D2>,
    ) -> Self::Val<D_OUT>;

    /// Add constraint `x == 0`.
    fn add_constraint<const D: usize>(&mut self, x: Self::Val<D>);

    /// Add bit constraint `x * (x + 1) == 0`.
    #[inline]
    fn add_bit_constraint(&mut self, x: Self::Bit<1>) {
        let x_plus_1 = self.bit_add_const(x, 1);
        let prod = self.mul_bit_bit::<1, 1, 2>(x, x_plus_1);
        let v = self.bit_to_val(prod);
        self.add_constraint(v);
    }

    /// Load 8 consecutive witness bits and combine them into a GF(256) subfield element of GF(2^128).
    #[inline]
    fn load_witness_8_bits_and_combine(&self, bit_index: usize) -> Self::Val<1> {
        let mut out = self.bit_to_val(self.get_witness_bit(bit_index));
        for j in 1..8 {
            let b = self.bit_to_val(self.get_witness_bit(bit_index + j));
            let scaled = self.val_scale(embed_gf256(1u8 << j), b);
            out = self.val_add(out, scaled);
        }
        out
    }
}

/// Prover committed bit of degree `D`: `mac[0] + mac[1]*X + ... + mac[D-1]*X^{D-1} + val*X^D`.
#[derive(Clone, Copy, Debug)]
pub struct ProverBit<const D: usize> {
    pub mac: [Poly128; D],
    pub val: u8,
}

/// Prover committed GF(2^128) element of degree `D`: `coeffs[0] + ... + coeffs[D]*X^D`.
#[derive(Clone, Copy, Debug)]
pub struct ProverVal<const D: usize> {
    pub coeffs: [Poly128; D],
    pub top: Poly128, // coefficient of X^D (the value)
}

pub struct QsProver<'a, const MAX_DEG: usize> {
    witness: &'a [u8],
    macs: &'a [[u8; 16]],
    key_secpar: Poly128,
    key_64: u64,
    hash_combination: [Poly128; 2],
    state_secpar: [UHasher128; MAX_DEG],
    state_64: [UHasher128Key64; MAX_DEG],
}

impl<'a, const MAX_DEG: usize> QsProver<'a, MAX_DEG> {
    pub fn new(
        witness: &'a [u8],
        macs: &'a [[u8; 16]],
        chal2: &[u8; QS_CHALLENGE_BYTES],
    ) -> Self {
        let hash_combination = [
            Poly128::from_slice(&chal2[0..16]),
            Poly128::from_slice(&chal2[16..32]),
        ];
        let key_secpar = Poly128::from_slice(&chal2[32..48]);
        let key_64 = u64::from_le_bytes(chal2[48..56].try_into().unwrap());
        Self {
            witness,
            macs,
            key_secpar,
            key_64,
            hash_combination,
            state_secpar: [UHasher128::new(); MAX_DEG],
            state_64: [UHasher128Key64::new(); MAX_DEG],
        }
    }

    pub fn prove(
        &self,
        u_mask: &[[u8; 16]],
        v_mask: &[[u8; 16]],
        proof_out: &mut [u8],
        check_out: &mut [u8; QS_CHECK_BYTES],
    ) {
        let mut masks = [Poly128::ZERO; MAX_DEG];
        for i in 0..(MAX_DEG - 1) {
            masks[i] = masks[i].add(Poly128::from_bytes(&v_mask[i]));
            masks[i + 1] = Poly128::from_bytes(&u_mask[i]);
        }

        for i in 0..MAX_DEG {
            let h0 = self.state_secpar[i].finalize();
            let h1 = self.state_64[i].finalize();
            let res = masks[i]
                .add(self.hash_combination[0].mul(h0))
                .add(self.hash_combination[1].mul(h1));
            if i == 0 {
                *check_out = res.to_bytes();
            } else {
                proof_out[(i - 1) * 16..i * 16].copy_from_slice(&res.to_bytes());
            }
        }
    }
}

impl<'a, const MAX_DEG: usize> QsBackend for QsProver<'a, MAX_DEG> {
    type Bit<const D: usize> = ProverBit<D>;
    type Val<const D: usize> = ProverVal<D>;

    #[inline]
    fn max_degree(&self) -> usize {
        MAX_DEG
    }

    #[inline]
    fn get_witness_bit(&self, bit_index: usize) -> ProverBit<1> {
        let val = (self.witness[bit_index / 8] >> (bit_index % 8)) & 1;
        let mac = Poly128::from_bytes(&self.macs[bit_index]);
        ProverBit { mac: [mac], val }
    }

    #[inline]
    fn const_bit<const D: usize>(&self, bit: u8) -> ProverBit<D> {
        ProverBit {
            mac: [Poly128::ZERO; D],
            val: bit & 1,
        }
    }

    #[inline]
    fn const_val<const D: usize>(&self, val: Poly128) -> ProverVal<D> {
        ProverVal {
            coeffs: [Poly128::ZERO; D],
            top: val,
        }
    }

    #[inline]
    fn bit_to_val<const D: usize>(&self, x: ProverBit<D>) -> ProverVal<D> {
        ProverVal {
            coeffs: x.mac,
            top: Poly128::from_bit(x.val),
        }
    }

    #[inline]
    fn bit_add<const D: usize>(&self, a: ProverBit<D>, b: ProverBit<D>) -> ProverBit<D> {
        let mut mac = [Poly128::ZERO; D];
        for i in 0..D {
            mac[i] = a.mac[i].add(b.mac[i]);
        }
        ProverBit {
            mac,
            val: a.val ^ b.val,
        }
    }

    #[inline]
    fn bit_add_const<const D: usize>(&self, mut a: ProverBit<D>, bit: u8) -> ProverBit<D> {
        a.val ^= bit & 1;
        a
    }

    #[inline]
    fn bit_lift<const D1: usize, const D2: usize>(&self, a: ProverBit<D1>) -> ProverBit<D2> {
        debug_assert!(D1 <= D2);
        let shift = D2 - D1;
        let mut mac = [Poly128::ZERO; D2];
        for i in 0..D1 {
            mac[i + shift] = a.mac[i];
        }
        ProverBit { mac, val: a.val }
    }

    #[inline]
    fn val_add<const D: usize>(&self, a: ProverVal<D>, b: ProverVal<D>) -> ProverVal<D> {
        let mut coeffs = [Poly128::ZERO; D];
        for i in 0..D {
            coeffs[i] = a.coeffs[i].add(b.coeffs[i]);
        }
        ProverVal {
            coeffs,
            top: a.top.add(b.top),
        }
    }

    #[inline]
    fn val_add_const<const D: usize>(&self, mut a: ProverVal<D>, c: Poly128) -> ProverVal<D> {
        a.top = a.top.add(c);
        a
    }

    #[inline]
    fn val_scale<const D: usize>(&self, c: Poly128, a: ProverVal<D>) -> ProverVal<D> {
        let mut coeffs = [Poly128::ZERO; D];
        for i in 0..D {
            coeffs[i] = c.mul(a.coeffs[i]);
        }
        ProverVal {
            coeffs,
            top: c.mul(a.top),
        }
    }

    #[inline]
    fn val_lift<const D1: usize, const D2: usize>(&self, a: ProverVal<D1>) -> ProverVal<D2> {
        debug_assert!(D1 <= D2);
        let shift = D2 - D1;
        let mut coeffs = [Poly128::ZERO; D2];
        for i in 0..D1 {
            coeffs[i + shift] = a.coeffs[i];
        }
        ProverVal { coeffs, top: a.top }
    }

    #[inline]
    fn mul_bit_bit<const D1: usize, const D2: usize, const D_OUT: usize>(
        &self,
        a: ProverBit<D1>,
        b: ProverBit<D2>,
    ) -> ProverBit<D_OUT> {
        debug_assert_eq!(D1 + D2, D_OUT);
        let mut mac = [Poly128::ZERO; D_OUT];
        for i in 0..D1 {
            for j in 0..D2 {
                mac[i + j] = mac[i + j].add(a.mac[i].mul(b.mac[j]));
            }
        }
        for i in 0..D1 {
            mac[i + D2] = mac[i + D2].add(a.mac[i].mul_bit(b.val));
        }
        for j in 0..D2 {
            mac[j + D1] = mac[j + D1].add(b.mac[j].mul_bit(a.val));
        }
        ProverBit {
            mac,
            val: a.val & b.val,
        }
    }

    #[inline]
    fn mul_bit_val<const D1: usize, const D2: usize, const D_OUT: usize>(
        &self,
        a: ProverBit<D1>,
        b: ProverVal<D2>,
    ) -> ProverVal<D_OUT> {
        debug_assert_eq!(D1 + D2, D_OUT);
        let mut coeffs = [Poly128::ZERO; D_OUT];
        for i in 0..D1 {
            for j in 0..D2 {
                coeffs[i + j] = coeffs[i + j].add(a.mac[i].mul(b.coeffs[j]));
            }
            coeffs[i + D2] = coeffs[i + D2].add(a.mac[i].mul(b.top));
        }
        for j in 0..D2 {
            coeffs[j + D1] = coeffs[j + D1].add(b.coeffs[j].mul_bit(a.val));
        }
        ProverVal {
            coeffs,
            top: b.top.mul_bit(a.val),
        }
    }

    #[inline]
    fn mul_val_val<const D1: usize, const D2: usize, const D_OUT: usize>(
        &self,
        a: ProverVal<D1>,
        b: ProverVal<D2>,
    ) -> ProverVal<D_OUT> {
        debug_assert_eq!(D1 + D2, D_OUT);
        let mut coeffs = [Poly128::ZERO; D_OUT];
        for i in 0..D1 {
            for j in 0..D2 {
                coeffs[i + j] = coeffs[i + j].add(a.coeffs[i].mul(b.coeffs[j]));
            }
            coeffs[i + D2] = coeffs[i + D2].add(a.coeffs[i].mul(b.top));
        }
        for j in 0..D2 {
            coeffs[j + D1] = coeffs[j + D1].add(a.top.mul(b.coeffs[j]));
        }
        ProverVal {
            coeffs,
            top: a.top.mul(b.top),
        }
    }

    #[inline]
    fn add_constraint<const D: usize>(&mut self, x: ProverVal<D>) {
        debug_assert!(D <= MAX_DEG);
        debug_assert_eq!(
            x.top,
            Poly128::ZERO,
            "QuickSilver constraint violated in prover!"
        );
        let shift = MAX_DEG - D;
        for i in 0..shift {
            self.state_secpar[i].update(self.key_secpar, Poly128::ZERO);
            self.state_64[i].update(self.key_64, Poly128::ZERO);
        }
        for i in 0..D {
            self.state_secpar[i + shift].update(self.key_secpar, x.coeffs[i]);
            self.state_64[i + shift].update(self.key_64, x.coeffs[i]);
        }
    }
}

/// Verifier committed value (both bits and GF(2^128) elements are represented identically).
#[derive(Clone, Copy, Debug)]
pub struct VerifierElem<const D: usize>(pub Poly128);

pub struct QsVerifier<'a, const MAX_DEG: usize> {
    macs: &'a [[u8; 16]],
    delta_powers: [Poly128; MAX_DEG], // delta_powers[k] = Delta^(k+1)
    key_secpar: Poly128,
    key_64: u64,
    hash_combination: [Poly128; 2],
    state_secpar: UHasher128,
    state_64: UHasher128Key64,
}

impl<'a, const MAX_DEG: usize> QsVerifier<'a, MAX_DEG> {
    pub fn new(
        macs: &'a [[u8; 16]],
        delta: &[u8; 16],
        chal2: &[u8; QS_CHALLENGE_BYTES],
    ) -> Self {
        let hash_combination = [
            Poly128::from_slice(&chal2[0..16]),
            Poly128::from_slice(&chal2[16..32]),
        ];
        let key_secpar = Poly128::from_slice(&chal2[32..48]);
        let key_64 = u64::from_le_bytes(chal2[48..56].try_into().unwrap());

        let d = Poly128::from_bytes(delta);
        let mut delta_powers = [Poly128::ZERO; MAX_DEG];
        delta_powers[0] = d;
        for i in 1..MAX_DEG {
            delta_powers[i] = delta_powers[i - 1].mul(d);
        }

        Self {
            macs,
            delta_powers,
            key_secpar,
            key_64,
            hash_combination,
            state_secpar: UHasher128::new(),
            state_64: UHasher128Key64::new(),
        }
    }

    pub fn verify(
        &self,
        q_mask: &[[u8; 16]],
        proof: &[u8],
        check_out: &mut [u8; QS_CHECK_BYTES],
    ) {
        let mut mask = Poly128::ZERO;
        if MAX_DEG >= 2 {
            mask = Poly128::from_bytes(&q_mask[0]);
            for i in 1..(MAX_DEG - 1) {
                let p_i = Poly128::from_slice(&proof[(i - 1) * 16..i * 16]);
                let coeff = p_i.add(Poly128::from_bytes(&q_mask[i]));
                mask = mask.add(coeff.mul(self.delta_powers[i - 1]));
            }
            let p_last = Poly128::from_slice(&proof[(MAX_DEG - 2) * 16..(MAX_DEG - 1) * 16]);
            mask = mask.add(p_last.mul(self.delta_powers[MAX_DEG - 2]));
        }

        let h0 = self.state_secpar.finalize();
        let h1 = self.state_64.finalize();
        let res = mask
            .add(self.hash_combination[0].mul(h0))
            .add(self.hash_combination[1].mul(h1));
        *check_out = res.to_bytes();
    }
}

impl<'a, const MAX_DEG: usize> QsBackend for QsVerifier<'a, MAX_DEG> {
    type Bit<const D: usize> = VerifierElem<D>;
    type Val<const D: usize> = VerifierElem<D>;

    #[inline]
    fn max_degree(&self) -> usize {
        MAX_DEG
    }

    #[inline]
    fn get_witness_bit(&self, bit_index: usize) -> VerifierElem<1> {
        VerifierElem(Poly128::from_bytes(&self.macs[bit_index]))
    }

    #[inline]
    fn const_bit<const D: usize>(&self, bit: u8) -> VerifierElem<D> {
        if D == 0 {
            VerifierElem(Poly128::from_bit(bit))
        } else {
            VerifierElem(self.delta_powers[D - 1].mul_bit(bit))
        }
    }

    #[inline]
    fn const_val<const D: usize>(&self, val: Poly128) -> VerifierElem<D> {
        if D == 0 {
            VerifierElem(val)
        } else {
            VerifierElem(val.mul(self.delta_powers[D - 1]))
        }
    }

    #[inline]
    fn bit_to_val<const D: usize>(&self, x: VerifierElem<D>) -> VerifierElem<D> {
        x
    }

    #[inline]
    fn bit_add<const D: usize>(&self, a: VerifierElem<D>, b: VerifierElem<D>) -> VerifierElem<D> {
        VerifierElem(a.0.add(b.0))
    }

    #[inline]
    fn bit_add_const<const D: usize>(&self, a: VerifierElem<D>, bit: u8) -> VerifierElem<D> {
        let c = self.const_bit::<D>(bit);
        VerifierElem(a.0.add(c.0))
    }

    #[inline]
    fn bit_lift<const D1: usize, const D2: usize>(
        &self,
        a: VerifierElem<D1>,
    ) -> VerifierElem<D2> {
        debug_assert!(D1 <= D2);
        if D1 == D2 {
            VerifierElem(a.0)
        } else {
            VerifierElem(a.0.mul(self.delta_powers[D2 - D1 - 1]))
        }
    }

    #[inline]
    fn val_add<const D: usize>(&self, a: VerifierElem<D>, b: VerifierElem<D>) -> VerifierElem<D> {
        VerifierElem(a.0.add(b.0))
    }

    #[inline]
    fn val_add_const<const D: usize>(&self, a: VerifierElem<D>, c: Poly128) -> VerifierElem<D> {
        let cc = self.const_val::<D>(c);
        VerifierElem(a.0.add(cc.0))
    }

    #[inline]
    fn val_scale<const D: usize>(&self, c: Poly128, a: VerifierElem<D>) -> VerifierElem<D> {
        VerifierElem(c.mul(a.0))
    }

    #[inline]
    fn val_lift<const D1: usize, const D2: usize>(
        &self,
        a: VerifierElem<D1>,
    ) -> VerifierElem<D2> {
        self.bit_lift::<D1, D2>(a)
    }

    #[inline]
    fn mul_bit_bit<const D1: usize, const D2: usize, const D_OUT: usize>(
        &self,
        a: VerifierElem<D1>,
        b: VerifierElem<D2>,
    ) -> VerifierElem<D_OUT> {
        debug_assert_eq!(D1 + D2, D_OUT);
        VerifierElem(a.0.mul(b.0))
    }

    #[inline]
    fn mul_bit_val<const D1: usize, const D2: usize, const D_OUT: usize>(
        &self,
        a: VerifierElem<D1>,
        b: VerifierElem<D2>,
    ) -> VerifierElem<D_OUT> {
        debug_assert_eq!(D1 + D2, D_OUT);
        VerifierElem(a.0.mul(b.0))
    }

    #[inline]
    fn mul_val_val<const D1: usize, const D2: usize, const D_OUT: usize>(
        &self,
        a: VerifierElem<D1>,
        b: VerifierElem<D2>,
    ) -> VerifierElem<D_OUT> {
        debug_assert_eq!(D1 + D2, D_OUT);
        VerifierElem(a.0.mul(b.0))
    }

    #[inline]
    fn add_constraint<const D: usize>(&mut self, x: VerifierElem<D>) {
        debug_assert!(D <= MAX_DEG);
        let mac = if D == MAX_DEG {
            x.0
        } else {
            x.0.mul(self.delta_powers[MAX_DEG - D - 1])
        };
        self.state_secpar.update(self.key_secpar, mac);
        self.state_64.update(self.key_64, mac);
    }
}
