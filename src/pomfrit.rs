//! PomFRIT (<https://ia.cr/2026/109>), a post-quantum blind signature based on UOV and VOLEitH.

use crate::crt_tables::SECPAR_BYTES;
use crate::ct::ct_eq_bytes;
use crate::dst::{
    Dst, POMFRIT_COMBINE_DST, POMFRIT_PROOF_DST, POMFRIT_REFRESHER_DST, POMFRIT_SEED_DST,
    POMFRIT_TARGET_DST, POMFRIT_VERSION,
};
use crate::gf::{embed_gf256, Poly128};
use crate::shake::Shake;
use crate::uov::{self, qs_eval_combined_public_map, Combination, PublicKey, PublicKeyDigest};
use crate::voleith::quicksilver::{QsBackend, QS_CHALLENGE_BYTES};
use crate::voleith::{
    voleith_prove_commit, voleith_verify_commit, voleith_vole_gen, voleith_vole_reconstruct,
    PendingProof, ProveSeed, VoleithRelation,
};

pub const VERSION: u8 = POMFRIT_VERSION;
pub const SEED_BYTES: usize = 32;
pub const REFRESHER_BYTES: usize = 2 * SECPAR_BYTES; // 32
pub const SIGNATURE_BYTES: usize = 5643;

pub type Seed = [u8; SEED_BYTES];
pub type IssueRequest = uov::Target;
pub type IssueResponse = uov::Preimage;
pub type BlindSignature = [u8; SIGNATURE_BYTES];

const WIT_OFF_R: usize = 0;
const WIT_OFF_S: usize = WIT_OFF_R + uov::M;
const REDEEM_WITNESS_BYTES: usize = WIT_OFF_S + uov::N; // 164
const REDEEM_WITNESS_BITS: usize = 8 * REDEEM_WITNESS_BYTES; // 1312
const REDEEM_QS_DEGREE: usize = 2;

struct RedeemInstance<'a> {
    pk: &'a PublicKey,
    h: uov::Target,
}

struct RedeemRelation;

impl VoleithRelation for RedeemRelation {
    type Instance<'a> = RedeemInstance<'a>;

    const WITNESS_BYTES: usize = REDEEM_WITNESS_BYTES;
    const WITNESS_PREFIX_BYTES: usize = uov::M;
    const QS_DEGREE: usize = REDEEM_QS_DEGREE;
    // PomFRIT must NOT reuse witness rows for CRT masks (r is derivable from h and t).
    const REUSE_CRT_WITNESS: bool = false;
    const DST: Dst = POMFRIT_PROOF_DST;

    fn hash_instance(hasher: &mut Shake, x: &Self::Instance<'_>) {
        hasher.update(x.pk.digest());
        hasher.update(&x.h);
    }

    fn constraints<Q: QsBackend>(
        qs: &mut Q,
        x: &Self::Instance<'_>,
        chal2: &[u8; QS_CHALLENGE_BYTES],
    ) {
        // Bit constraints
        for i in 0..REDEEM_WITNESS_BITS {
            let b = qs.get_witness_bit(i);
            qs.add_bit_constraint(b);
        }

        // l(P(s))
        let l = Combination::from_chal2(chal2, &POMFRIT_COMBINE_DST);
        let s: [Q::Val<1>; uov::N] =
            core::array::from_fn(|i| qs.load_witness_8_bits_and_combine(8 * (WIT_OFF_S + i)));
        let lp = qs_eval_combined_public_map(qs, x.pk, &s, &l);

        // l(P(s) + h + r) = 0
        let mut lr = qs.const_val::<1>(Poly128::ZERO);
        let mut lh = Poly128::ZERO;
        for k in 0..uov::M {
            let r_k = qs.load_witness_8_bits_and_combine(8 * (WIT_OFF_R + k));
            lr = qs.val_add(lr, qs.val_scale(l.coeff(k), r_k));
            lh = lh.add(l.coeff(k).mul(embed_gf256(x.h[k])));
        }
        let lr_plus_lh = qs.val_add_const(lr, lh);
        let rhs = qs.val_lift::<1, 2>(lr_plus_lh);
        let diff = qs.val_add(lp, rhs);
        qs.add_constraint(diff);
    }
}

const PROOF_BYTES: usize = RedeemRelation::LAYOUT.total_bytes;
const SIG_OFF_PROOF: usize = 0;
const SIG_OFF_PROOF_CORRECTION: usize = SIG_OFF_PROOF + RedeemRelation::LAYOUT.off_correction;
const SIG_OFF_REFRESHER_COM: usize = SIG_OFF_PROOF + PROOF_BYTES;
const SIG_OFF_REFRESHER: usize = SIG_OFF_REFRESHER_COM + REFRESHER_BYTES;

const _: () = assert!(SIGNATURE_BYTES == SIG_OFF_REFRESHER + REFRESHER_BYTES);

fn commit_to_refresher(refresher: &[u8; REFRESHER_BYTES]) -> [u8; REFRESHER_BYTES] {
    let mut h = Shake::new_128();
    h.update(&POMFRIT_REFRESHER_DST);
    h.update(refresher);
    h.finalize_array()
}

fn hash_to_target(pk: &PublicKey, sig: &BlindSignature, chal1: &[u8], msg: &[u8]) -> uov::Target {
    let layout = RedeemRelation::LAYOUT;
    let mut h = Shake::new_128();
    h.update(&POMFRIT_TARGET_DST);
    h.update(pk.digest());
    h.update(chal1);
    h.update(&sig[layout.off_vole_check..layout.off_vole_check + layout.size_vole_check]);
    h.update(&sig[SIG_OFF_PROOF_CORRECTION..SIG_OFF_PROOF_CORRECTION + uov::M]);
    h.update(msg);
    h.finalize_array()
}

/// Client state while awaiting the response from the Issuer.
pub struct PendingBlindSignature {
    pk_digest: PublicKeyDigest,
    t: IssueRequest,
    h: uov::Target,
    sig: Box<BlindSignature>,
    pending: PendingProof,
}

impl PendingBlindSignature {
    /// Consume the response from the Issuer and return the blind signature.
    /// Returns `None` if the response is invalid.
    /// Panics if `pk` does not match the public key passed to `issue_request`.
    pub fn finalize_issue(
        mut self,
        pk: &PublicKey,
        response: &IssueResponse,
    ) -> Option<BlindSignature> {
        assert_eq!(
            *pk.digest(),
            self.pk_digest,
            "PomFRIT: public key differs from the one in the issue request"
        );
        if pk.eval(response) != self.t {
            return None;
        }
        let refresher: [u8; REFRESHER_BYTES] = self.sig
            [SIG_OFF_REFRESHER..SIG_OFF_REFRESHER + REFRESHER_BYTES]
            .try_into()
            .unwrap();
        let inst = RedeemInstance { pk, h: self.h };
        voleith_prove_commit::<RedeemRelation, REDEEM_QS_DEGREE>(
            &mut self.sig[SIG_OFF_PROOF..SIG_OFF_PROOF + PROOF_BYTES],
            &inst,
            response,
            self.pending,
            &refresher,
        );
        Some(*self.sig)
    }
}

pub struct IssueRequestResult {
    pub pending: PendingBlindSignature,
    pub request: IssueRequest,
}

/// Deterministic version of `issue_request` taking an explicit 32-byte seed.
pub fn issue_request_with_seed(pk: &PublicKey, msg: &[u8], seed: &Seed) -> IssueRequestResult {
    let mut sig = Box::new([0u8; SIGNATURE_BYTES]);

    let mut rho: ProveSeed = [0u8; SECPAR_BYTES];
    let mut refresher = [0u8; REFRESHER_BYTES];
    let mut r: uov::Target = [0u8; uov::M];
    {
        let mut xof = Shake::new_128();
        xof.update(&POMFRIT_SEED_DST);
        xof.update(seed);
        xof.update(pk.digest());
        xof.update(msg);
        xof.squeeze(&mut rho);
        xof.squeeze(&mut refresher);
        xof.squeeze(&mut r);
    }
    sig[SIG_OFF_REFRESHER..SIG_OFF_REFRESHER + REFRESHER_BYTES].copy_from_slice(&refresher);
    let refresher_com = commit_to_refresher(&refresher);
    sig[SIG_OFF_REFRESHER_COM..SIG_OFF_REFRESHER_COM + REFRESHER_BYTES]
        .copy_from_slice(&refresher_com);

    let pending = voleith_vole_gen::<RedeemRelation>(
        &mut sig[SIG_OFF_PROOF..SIG_OFF_PROOF + PROOF_BYTES],
        None,
        &r,
        &rho,
        &refresher_com,
    );

    let h = hash_to_target(pk, &sig, &pending.chal1, msg);
    let mut t = [0u8; uov::M];
    for i in 0..uov::M {
        t[i] = h[i] ^ r[i];
    }

    IssueRequestResult {
        pending: PendingBlindSignature {
            pk_digest: *pk.digest(),
            t,
            h,
            sig,
            pending,
        },
        request: t,
    }
}

/// Request issuance for `msg` under public key `pk`.
pub fn issue_request(pk: &PublicKey, msg: &[u8]) -> IssueRequestResult {
    let mut seed = [0u8; SEED_BYTES];
    getrandom::getrandom(&mut seed).expect("OS RNG failed");
    issue_request_with_seed(pk, msg, &seed)
}

/// Issue a blind signature under secret key `sk`.
pub fn issue_response(sk: &uov::SecretKey, request: &IssueRequest) -> IssueResponse {
    sk.derive_preimage(request)
}

/// Verify a PomFRIT blind signature `sig` on `msg` under public key `pk`.
pub fn verify(pk: &PublicKey, msg: &[u8], sig: &BlindSignature) -> bool {
    let proof = &sig[SIG_OFF_PROOF..SIG_OFF_PROOF + PROOF_BYTES];
    let refresher_com: &[u8; REFRESHER_BYTES] = sig
        [SIG_OFF_REFRESHER_COM..SIG_OFF_REFRESHER_COM + REFRESHER_BYTES]
        .try_into()
        .unwrap();
    let refresher: &[u8; REFRESHER_BYTES] = sig
        [SIG_OFF_REFRESHER..SIG_OFF_REFRESHER + REFRESHER_BYTES]
        .try_into()
        .unwrap();

    let expected_com = commit_to_refresher(refresher);
    if !ct_eq_bytes(&expected_com, refresher_com) {
        return false;
    }

    let Some(pending) = voleith_vole_reconstruct::<RedeemRelation>(proof, None, refresher_com)
    else {
        return false;
    };

    let h = hash_to_target(pk, sig, &pending.chal1, msg);
    let inst = RedeemInstance { pk, h };
    voleith_verify_commit::<RedeemRelation, REDEEM_QS_DEGREE>(proof, &inst, pending, refresher)
}
