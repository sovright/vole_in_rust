//! Generic FAEST v3 VOLE-in-the-Head (VOLEitH) proof system, matching `vole-mole/src/voleith.hpp`.
//!
//! Supports:
//! - Delayed instance binding (used by PomFRIT)
//! - Partial witness binding (prefix in step 1, suffix in step 2)
//! - Optional `chal1_binder` and `chal2_binder`
//! - Challenge-dependent constraints (`chal2` passed to `Relation::constraints`)
//! - Optional separate CRT label rows (`REUSE_CRT_WITNESS = false` for PomFRIT, `true` for IHAT/ACT)

pub mod bavc;
pub mod kos_vole_check;
pub mod quicksilver;
pub mod small_vole;
pub mod vole_commit;

use crate::crt_tables::SECPAR_BYTES;
use crate::ct::ct_eq_bytes;
use crate::dst::Dst;
use crate::shake::Shake;
use bavc::{grind_and_open, OPEN_SIZE};
use kos_vole_check::{
    kos_vole_check_receiver, kos_vole_check_sender, VOLE_CHECK_CHALLENGE_BYTES,
    VOLE_CHECK_PROOF_BYTES,
};
use quicksilver::{QsBackend, QsProver, QsVerifier, QS_CHALLENGE_BYTES, QS_CHECK_BYTES};
use vole_commit::{
    crt_lift_delta, crt_vole_commit, crt_vole_reconstruct, ProverVoleData, VerifierVoleData,
    VoleParams,
};

pub type ProveSeed = [u8; SECPAR_BYTES];

/// Byte layout of a FAEST v3 VOLEitH proof.
#[allow(dead_code)]
#[derive(Clone, Copy, Debug)]
pub struct ProofLayout {
    pub params: VoleParams,
    pub off_vole_commit_corr: usize,
    pub size_vole_commit_corr: usize,
    pub off_vole_commit_cmult: usize,
    pub size_vole_commit_cmult: usize,
    pub off_vole_check: usize,
    pub size_vole_check: usize,
    pub off_correction: usize,
    pub size_correction: usize,
    pub off_qs_proof: usize,
    pub size_qs_proof: usize,
    pub off_veccom_open: usize,
    pub size_veccom_open: usize,
    pub off_delta: usize,
    pub size_delta: usize,
    pub off_iv_pre: usize,
    pub size_iv_pre: usize,
    pub off_grinding_ctr: usize,
    pub size_grinding_ctr: usize,
    pub total_bytes: usize,
}

impl ProofLayout {
    pub const fn new(witness_bytes: usize, qs_degree: usize, reuse_crt_witness: bool) -> Self {
        let params = VoleParams {
            witness_bytes,
            qs_degree,
            reuse_crt_witness,
        };
        let off_vole_commit_corr = 0;
        let size_vole_commit_corr = params.vole_commit_corrections_size();
        let off_vole_commit_cmult = off_vole_commit_corr + size_vole_commit_corr;
        let size_vole_commit_cmult = params.vole_commit_cmult_size();
        let off_vole_check = off_vole_commit_cmult + size_vole_commit_cmult;
        let size_vole_check = VOLE_CHECK_PROOF_BYTES;
        let off_correction = off_vole_check + size_vole_check;
        let size_correction = witness_bytes;
        let off_qs_proof = off_correction + size_correction;
        let size_qs_proof = (qs_degree - 1) * SECPAR_BYTES;
        let off_veccom_open = off_qs_proof + size_qs_proof;
        let size_veccom_open = OPEN_SIZE;
        let off_delta = off_veccom_open + size_veccom_open;
        let size_delta = SECPAR_BYTES;
        let off_iv_pre = off_delta + size_delta;
        let size_iv_pre = 16;
        let off_grinding_ctr = off_iv_pre + size_iv_pre;
        let size_grinding_ctr = 4;
        let total_bytes = off_grinding_ctr + size_grinding_ctr;

        Self {
            params,
            off_vole_commit_corr,
            size_vole_commit_corr,
            off_vole_commit_cmult,
            size_vole_commit_cmult,
            off_vole_check,
            size_vole_check,
            off_correction,
            size_correction,
            off_qs_proof,
            size_qs_proof,
            off_veccom_open,
            size_veccom_open,
            off_delta,
            size_delta,
            off_iv_pre,
            size_iv_pre,
            off_grinding_ctr,
            size_grinding_ctr,
            total_bytes,
        }
    }
}

/// Trait implemented by every VOLE-MOLE relation (PomFRIT, IHAT, Unbound IHAT, ACT).
pub trait VoleithRelation {
    type Instance<'a>;

    const WITNESS_BYTES: usize;
    const WITNESS_PREFIX_BYTES: usize;
    const QS_DEGREE: usize;
    const REUSE_CRT_WITNESS: bool;
    const DST: Dst;

    const LAYOUT: ProofLayout =
        ProofLayout::new(Self::WITNESS_BYTES, Self::QS_DEGREE, Self::REUSE_CRT_WITNESS);

    fn hash_instance(hasher: &mut Shake, instance: &Self::Instance<'_>);

    fn constraints<Q: QsBackend>(
        qs: &mut Q,
        instance: &Self::Instance<'_>,
        chal2: &[u8; QS_CHALLENGE_BYTES],
    );
}

/// `mu <- H_2^0(instance || dst)` or `H_2^4(dst)` for delayed instance binding.
fn hash_mu<R: VoleithRelation>(instance: Option<&R::Instance<'_>>) -> [u8; 32] {
    let mut hasher = Shake::new_128();
    if let Some(inst) = instance {
        R::hash_instance(&mut hasher, inst);
    }
    hasher.update(&R::DST);
    let domain_sep = if instance.is_some() { 0u8 } else { 4u8 };
    hasher.update_byte(8 + domain_sep);
    hasher.finalize_array()
}

/// Prover state between step 1 (`voleith_vole_gen`) and step 2 (`voleith_prove_commit`).
pub struct PendingProof {
    pub chal1: [u8; VOLE_CHECK_CHALLENGE_BYTES],
    chal2_hasher: Shake,
    vole_com_data: ProverVoleData,
    delayed_instance: bool,
    witness: Vec<u8>,
}

/// Step 1 of proof generation: VOLE generation and prefix witness commitment.
pub fn voleith_vole_gen<R: VoleithRelation>(
    proof: &mut [u8],
    instance: Option<&R::Instance<'_>>,
    witness_prefix: &[u8],
    rho: &ProveSeed,
    chal1_binder: &[u8],
) -> PendingProof {
    let layout = R::LAYOUT;
    assert_eq!(proof.len(), layout.total_bytes);
    assert_eq!(witness_prefix.len(), R::WITNESS_PREFIX_BYTES);

    let mu = hash_mu::<R>(instance);

    // (seed, iv_pre) <- H_3(witness_prefix || mu || rho)
    let mut seed = [0u8; 16];
    let mut iv_pre = [0u8; 16];
    {
        let mut hasher = Shake::new_128();
        hasher.update(witness_prefix);
        hasher.update(&mu);
        hasher.update(rho);
        hasher.update_byte(3);
        let out: [u8; 32] = hasher.finalize_array();
        seed.copy_from_slice(&out[0..16]);
        iv_pre.copy_from_slice(&out[16..32]);
    }
    proof[layout.off_iv_pre..layout.off_iv_pre + 16].copy_from_slice(&iv_pre);

    // iv <- H_4(iv_pre || mu)
    let iv: [u8; 16] = {
        let mut hasher = Shake::new_128();
        hasher.update(&iv_pre);
        hasher.update(&mu);
        hasher.update_byte(4);
        hasher.finalize_array()
    };

    let mut vole_commit_check = [0u8; 32];
    let (corr_slice, rest) =
        proof[layout.off_vole_commit_corr..].split_at_mut(layout.size_vole_commit_corr);
    let cmult_slice = &mut rest[..layout.size_vole_commit_cmult];

    let vole_com_data = crt_vole_commit(
        &seed,
        &iv,
        layout.params,
        corr_slice,
        &mut vole_commit_check,
        cmult_slice,
    );

    // chal1 <- H_2^1(mu || com || c_1..c_{tau-1} || c_mult || iv_pre || chal1_binder)
    let chal1: [u8; VOLE_CHECK_CHALLENGE_BYTES] = {
        let mut hasher = Shake::new_128();
        hasher.update(&mu);
        hasher.update(&vole_commit_check);
        hasher.update(
            &proof[layout.off_vole_commit_corr
                ..layout.off_vole_commit_corr + layout.size_vole_commit_corr],
        );
        hasher.update(
            &proof[layout.off_vole_commit_cmult
                ..layout.off_vole_commit_cmult + layout.size_vole_commit_cmult],
        );
        hasher.update(&iv_pre);
        hasher.update(chal1_binder);
        hasher.update_byte(8 + 1);
        hasher.finalize_array()
    };

    // Begin chal2 <- H_2^2(chal1 || u_tilde || h_V || [mu] || chal2_binder || d)
    let mut chal2_hasher = Shake::new_128();
    chal2_hasher.update(&chal1);
    let mut vole_check_proof = [0u8; VOLE_CHECK_PROOF_BYTES];
    kos_vole_check_sender(
        &vole_com_data.u[..layout.params.vole_correction_bytes()],
        &vole_com_data.v[..layout.params.vole_correction_rows()],
        &vole_com_data.u_mask,
        &vole_com_data.v_mask,
        R::QS_DEGREE,
        &chal1,
        &mut vole_check_proof,
        &mut chal2_hasher,
    );
    proof[layout.off_vole_check..layout.off_vole_check + VOLE_CHECK_PROOF_BYTES]
        .copy_from_slice(&vole_check_proof);

    // d = u + w for witness prefix
    for i in 0..R::WITNESS_PREFIX_BYTES {
        proof[layout.off_correction + i] = vole_com_data.u[i] ^ witness_prefix[i];
    }

    let mut witness = vec![0u8; R::WITNESS_BYTES];
    witness[..R::WITNESS_PREFIX_BYTES].copy_from_slice(witness_prefix);

    PendingProof {
        chal1,
        chal2_hasher,
        vole_com_data,
        delayed_instance: instance.is_none(),
        witness,
    }
}

/// Step 2 of proof generation: bind instance (if delayed) and witness suffix, run QuickSilver, grind and open.
pub fn voleith_prove_commit<R: VoleithRelation, const MAX_DEG: usize>(
    proof: &mut [u8],
    instance: &R::Instance<'_>,
    witness_suffix: &[u8],
    mut pending: PendingProof,
    chal2_binder: &[u8],
) {
    debug_assert_eq!(MAX_DEG, R::QS_DEGREE);
    let layout = R::LAYOUT;
    assert_eq!(proof.len(), layout.total_bytes);
    assert_eq!(witness_suffix.len(), R::WITNESS_BYTES - R::WITNESS_PREFIX_BYTES);

    pending.witness[R::WITNESS_PREFIX_BYTES..].copy_from_slice(witness_suffix);

    if pending.delayed_instance {
        let mu = hash_mu::<R>(Some(instance));
        pending.chal2_hasher.update(&mu);
    }
    pending.chal2_hasher.update(chal2_binder);

    for i in R::WITNESS_PREFIX_BYTES..R::WITNESS_BYTES {
        proof[layout.off_correction + i] = pending.vole_com_data.u[i] ^ pending.witness[i];
    }
    pending
        .chal2_hasher
        .update(&proof[layout.off_correction..layout.off_correction + layout.size_correction]);
    pending.chal2_hasher.update_byte(8 + 2);
    let chal2: [u8; QS_CHALLENGE_BYTES] = pending.chal2_hasher.finalize_array();

    let mut qs = QsProver::<MAX_DEG>::new(&pending.witness, &pending.vole_com_data.v, &chal2);
    R::constraints(&mut qs, instance, &chal2);

    let mut qs_check = [0u8; QS_CHECK_BYTES];
    qs.prove(
        &pending.vole_com_data.u_mask,
        &pending.vole_com_data.v_mask,
        &mut proof[layout.off_qs_proof..layout.off_qs_proof + layout.size_qs_proof],
        &mut qs_check,
    );

    // chal3 <- H_2^3(chal2 || qs_check || qs_proof || ctr)
    let mut grinding_hasher = Shake::new_128();
    grinding_hasher.update(&chal2);
    grinding_hasher.update(&qs_check);
    grinding_hasher.update(&proof[layout.off_qs_proof..layout.off_qs_proof + layout.size_qs_proof]);

    let mut delta = [0u8; 16];
    let mut opening = [0u8; OPEN_SIZE];
    let counter = grind_and_open(
        &pending.vole_com_data.tree,
        &pending.vole_com_data.hashed_leaves,
        &grinding_hasher,
        &mut delta,
        &mut opening,
    )
    .expect("VOLEitH: grinding failed");

    proof[layout.off_veccom_open..layout.off_veccom_open + OPEN_SIZE].copy_from_slice(&opening);
    proof[layout.off_delta..layout.off_delta + 16].copy_from_slice(&delta);
    proof[layout.off_grinding_ctr..layout.off_grinding_ctr + 4]
        .copy_from_slice(&counter.to_le_bytes());
}

/// One-shot prover (when full witness and instance are known up front).
pub fn voleith_prove<R: VoleithRelation, const MAX_DEG: usize>(
    proof: &mut [u8],
    witness: &[u8],
    instance: &R::Instance<'_>,
    rho: &ProveSeed,
) {
    let pending = voleith_vole_gen::<R>(
        proof,
        Some(instance),
        &witness[..R::WITNESS_PREFIX_BYTES],
        rho,
        &[],
    );
    voleith_prove_commit::<R, MAX_DEG>(
        proof,
        instance,
        &witness[R::WITNESS_PREFIX_BYTES..],
        pending,
        &[],
    );
}

/// Verifier state between step 1 (`voleith_vole_reconstruct`) and step 2 (`voleith_verify_commit`).
pub struct PendingVerification {
    pub chal1: [u8; VOLE_CHECK_CHALLENGE_BYTES],
    vole_com_data: VerifierVoleData,
    delta: [u8; 16], // CRT-lifted
    delayed_instance: bool,
}

/// Step 1 of verification: format checks + CRT VOLEReconstruct + `chal1`.
pub fn voleith_vole_reconstruct<R: VoleithRelation>(
    proof: &[u8],
    instance: Option<&R::Instance<'_>>,
    chal1_binder: &[u8],
) -> Option<PendingVerification> {
    let layout = R::LAYOUT;
    if proof.len() != layout.total_bytes {
        return None;
    }

    // Format check: top W_GRIND = 8 bits of delta must be zero.
    let delta_raw: [u8; 16] = proof[layout.off_delta..layout.off_delta + 16]
        .try_into()
        .unwrap();
    if delta_raw[15] != 0 {
        return None;
    }

    let mu = hash_mu::<R>(instance);

    let iv_pre: [u8; 16] = proof[layout.off_iv_pre..layout.off_iv_pre + 16]
        .try_into()
        .unwrap();
    let iv: [u8; 16] = {
        let mut hasher = Shake::new_128();
        hasher.update(&iv_pre);
        hasher.update(&mu);
        hasher.update_byte(4);
        hasher.finalize_array()
    };

    let opening: &[u8; OPEN_SIZE] = proof[layout.off_veccom_open..layout.off_veccom_open + OPEN_SIZE]
        .try_into()
        .unwrap();
    let commitment = &proof
        [layout.off_vole_commit_corr..layout.off_vole_commit_corr + layout.size_vole_commit_corr];
    let c_mult = &proof[layout.off_vole_commit_cmult
        ..layout.off_vole_commit_cmult + layout.size_vole_commit_cmult];

    let mut vole_commit_check = [0u8; 32];
    let vole_com_data = crt_vole_reconstruct(
        &iv,
        layout.params,
        &delta_raw,
        commitment,
        opening,
        &mut vole_commit_check,
        c_mult,
    )?;
    let delta = crt_lift_delta(&delta_raw);

    let chal1: [u8; VOLE_CHECK_CHALLENGE_BYTES] = {
        let mut hasher = Shake::new_128();
        hasher.update(&mu);
        hasher.update(&vole_commit_check);
        hasher.update(commitment);
        hasher.update(c_mult);
        hasher.update(&iv_pre);
        hasher.update(chal1_binder);
        hasher.update_byte(8 + 1);
        hasher.finalize_array()
    };

    Some(PendingVerification {
        chal1,
        vole_com_data,
        delta,
        delayed_instance: instance.is_none(),
    })
}

/// Step 2 of verification: KOS VOLE check + QuickSilver verification + `chal3` check.
pub fn voleith_verify_commit<R: VoleithRelation, const MAX_DEG: usize>(
    proof: &[u8],
    instance: &R::Instance<'_>,
    mut pending: PendingVerification,
    chal2_binder: &[u8],
) -> bool {
    debug_assert_eq!(MAX_DEG, R::QS_DEGREE);
    let layout = R::LAYOUT;
    if proof.len() != layout.total_bytes {
        return false;
    }

    let vole_check_proof: &[u8; VOLE_CHECK_PROOF_BYTES] = proof
        [layout.off_vole_check..layout.off_vole_check + VOLE_CHECK_PROOF_BYTES]
        .try_into()
        .unwrap();
    let correction = &proof[layout.off_correction..layout.off_correction + layout.size_correction];

    let mut hasher = Shake::new_128();
    hasher.update(&pending.chal1);
    kos_vole_check_receiver(
        &pending.delta,
        &pending.vole_com_data.q[..layout.params.vole_correction_rows()],
        &pending.vole_com_data.q_mask,
        R::QS_DEGREE,
        &pending.chal1,
        vole_check_proof,
        &mut hasher,
    );
    if pending.delayed_instance {
        let mu = hash_mu::<R>(Some(instance));
        hasher.update(&mu);
    }
    hasher.update(chal2_binder);
    hasher.update(correction);
    hasher.update_byte(8 + 2);
    let chal2: [u8; QS_CHALLENGE_BYTES] = hasher.finalize_array();

    // Apply correction d to verifier's VOLE keys on the witness rows: q_i ^= d_i * Delta
    for i in 0..(8 * R::WITNESS_BYTES) {
        if (correction[i / 8] >> (i % 8)) & 1 != 0 {
            for b in 0..16 {
                pending.vole_com_data.q[i][b] ^= pending.delta[b];
            }
        }
    }

    let mut qs = QsVerifier::<MAX_DEG>::new(&pending.vole_com_data.q, &pending.delta, &chal2);
    R::constraints(&mut qs, instance, &chal2);

    let qs_proof = &proof[layout.off_qs_proof..layout.off_qs_proof + layout.size_qs_proof];
    let mut qs_check = [0u8; QS_CHECK_BYTES];
    qs.verify(&pending.vole_com_data.q_mask, qs_proof, &mut qs_check);

    // chal3 <- H_2^3(chal2 || qs_check || qs_proof || ctr)
    let delta_check: [u8; 16] = {
        let mut h = Shake::new_128();
        h.update(&chal2);
        h.update(&qs_check);
        h.update(qs_proof);
        h.update(&proof[layout.off_grinding_ctr..layout.off_grinding_ctr + 4]);
        h.update_byte(8 + 3);
        h.finalize_array()
    };

    ct_eq_bytes(&proof[layout.off_delta..layout.off_delta + 16], &delta_check)
}

/// One-shot verifier.
pub fn voleith_verify<R: VoleithRelation, const MAX_DEG: usize>(
    proof: &[u8],
    instance: &R::Instance<'_>,
) -> bool {
    let Some(pending) = voleith_vole_reconstruct::<R>(proof, Some(instance), &[]) else {
        return false;
    };
    voleith_verify_commit::<R, MAX_DEG>(proof, instance, pending, &[])
}
