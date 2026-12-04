//! VOLE-IHAT (bound and unbound), a post-quantum Issuer-Hiding Anonymous Token protocol.

use zeroize::Zeroize;

use crate::crt_tables::SECPAR_BYTES;
use crate::ct::{ct_eq_mask, ct_is_zero_mask};
use crate::dst::{
    Dst, DST_BYTES, IHAT_COM_DST, IHAT_ISSUE_PROOF_DST, IHAT_ISSUE_SEED_DST,
    IHAT_REDEEM_COMBINE_DST, IHAT_REDEEM_PROOF_DST, IHAT_REDEEM_SEED_DST, IHAT_VERSION,
    UNBOUND_IHAT_COM_DST, UNBOUND_IHAT_DERIVE_DST, UNBOUND_IHAT_ISSUE_PROOF_DST,
    UNBOUND_IHAT_ISSUE_SEED_DST, UNBOUND_IHAT_REDEEM_COMBINE_DST, UNBOUND_IHAT_REDEEM_PROOF_DST,
    UNBOUND_IHAT_REDEEM_SEED_DST,
};
use crate::gf::Poly128;
use crate::keccak::{
    encode_committed_states, keccak_p800, qs_byte, qs_input, qs_keccak, InputMap, Kp800State,
    COMMITTED_STATES_BYTES, KECCAK_QS_DEGREE, KP800_STATE_BITS, KP800_STATE_BYTES, OUTPUT_DEGREE,
};
use crate::shake::Shake;
use crate::uov::{self, qs_eval_combined_public_map, Combination, PublicKey};
use crate::voleith::quicksilver::{QsBackend, QS_CHALLENGE_BYTES};
use crate::voleith::{voleith_prove, voleith_verify, ProveSeed, VoleithRelation};

pub const VERSION: u8 = IHAT_VERSION;
pub const MAX_ANCHORS: usize = 64;

pub const NF_BYTES: usize = 24;
pub const CTX_BYTES: usize = 16;
pub const CHALLENGE_DIGEST_BYTES: usize = 32;
pub const R_BYTES: usize = 16;
pub const NF_KEY_BYTES: usize = 16;
pub const SEED_BYTES: usize = 32;

pub const ISSUE_PROOF_BYTES: usize = 7272;
pub const ISSUE_REQUEST_BYTES: usize = uov::M + ISSUE_PROOF_BYTES;
pub const REDEEM_PROOF_BYTES: usize = 8751;
pub const REDEEM_REQUEST_BYTES: usize = NF_BYTES + REDEEM_PROOF_BYTES;

pub const UNBOUND_ISSUE_PROOF_BYTES: usize = 6864;
pub const UNBOUND_ISSUE_REQUEST_BYTES: usize = uov::M + UNBOUND_ISSUE_PROOF_BYTES;
pub const UNBOUND_REDEEM_PROOF_BYTES: usize = 12423;
pub const UNBOUND_REDEEM_REQUEST_BYTES: usize = NF_BYTES + UNBOUND_REDEEM_PROOF_BYTES;

pub type Nullifier = [u8; NF_BYTES];
pub type Context = [u8; CTX_BYTES];
pub type ChallengeDigest = [u8; CHALLENGE_DIGEST_BYTES];
pub type Opening = [u8; R_BYTES];
pub type NfKey = [u8; NF_KEY_BYTES];
pub type Commitment = uov::Target;
pub type Seed = [u8; SEED_BYTES];

pub type IssueRequest = [u8; ISSUE_REQUEST_BYTES];
pub type IssueResponse = uov::Preimage;
pub type RedeemRequest = [u8; REDEEM_REQUEST_BYTES];
pub type UnboundIssueRequest = [u8; UNBOUND_ISSUE_REQUEST_BYTES];
pub type UnboundRedeemRequest = [u8; UNBOUND_REDEEM_REQUEST_BYTES];

// --- Commitments & Derive ---

const COM_OFF_R: usize = DST_BYTES;
const COM_OFF_CTX_ISS: usize = COM_OFF_R + 25;
const COM_OFF_CTX_RED: usize = COM_OFF_CTX_ISS + CTX_BYTES;
const COM_OFF_NF: usize = COM_OFF_CTX_RED + CTX_BYTES;

fn encode_com_state(
    nf: &Nullifier,
    ctx_iss: &Context,
    ctx_red: &Context,
    r: &Opening,
) -> Kp800State {
    let mut state = [0u8; KP800_STATE_BYTES];
    state[0..DST_BYTES].copy_from_slice(&IHAT_COM_DST);
    state[COM_OFF_R..COM_OFF_R + R_BYTES].copy_from_slice(r);
    state[COM_OFF_CTX_ISS..COM_OFF_CTX_ISS + CTX_BYTES].copy_from_slice(ctx_iss);
    state[COM_OFF_CTX_RED..COM_OFF_CTX_RED + CTX_BYTES].copy_from_slice(ctx_red);
    state[COM_OFF_NF..COM_OFF_NF + NF_BYTES].copy_from_slice(nf);
    state
}

pub fn commit(
    nf: &Nullifier,
    ctx_iss: &Context,
    ctx_red: &Context,
    r: &Opening,
) -> Commitment {
    let out = keccak_p800(encode_com_state(nf, ctx_iss, ctx_red, r));
    out[0..uov::M].try_into().unwrap()
}

const UNBOUND_COM_OFF_R: usize = DST_BYTES;
const UNBOUND_COM_OFF_CTX_ISS: usize = UNBOUND_COM_OFF_R + 25;
const UNBOUND_COM_OFF_NF_KEY: usize = UNBOUND_COM_OFF_CTX_ISS + CTX_BYTES;

fn encode_unbound_com_state(nf_key: &NfKey, ctx_iss: &Context, r: &Opening) -> Kp800State {
    let mut state = [0u8; KP800_STATE_BYTES];
    state[0..DST_BYTES].copy_from_slice(&UNBOUND_IHAT_COM_DST);
    state[UNBOUND_COM_OFF_R..UNBOUND_COM_OFF_R + R_BYTES].copy_from_slice(r);
    state[UNBOUND_COM_OFF_CTX_ISS..UNBOUND_COM_OFF_CTX_ISS + CTX_BYTES].copy_from_slice(ctx_iss);
    state[UNBOUND_COM_OFF_NF_KEY..UNBOUND_COM_OFF_NF_KEY + NF_KEY_BYTES].copy_from_slice(nf_key);
    state
}

pub fn unbound_commit(nf_key: &NfKey, ctx_iss: &Context, r: &Opening) -> Commitment {
    let out = keccak_p800(encode_unbound_com_state(nf_key, ctx_iss, r));
    out[0..uov::M].try_into().unwrap()
}

const DERIVE_OFF_NF_KEY: usize = DST_BYTES;
const DERIVE_OFF_CTX_RED: usize = DERIVE_OFF_NF_KEY + 25;

fn encode_derive_state(nf_key: &NfKey, ctx_red: &Context) -> Kp800State {
    let mut state = [0u8; KP800_STATE_BYTES];
    state[0..DST_BYTES].copy_from_slice(&UNBOUND_IHAT_DERIVE_DST);
    state[DERIVE_OFF_NF_KEY..DERIVE_OFF_NF_KEY + NF_KEY_BYTES].copy_from_slice(nf_key);
    state[DERIVE_OFF_CTX_RED..DERIVE_OFF_CTX_RED + CTX_BYTES].copy_from_slice(ctx_red);
    state
}

pub fn derive(nf_key: &NfKey, ctx_red: &Context) -> Nullifier {
    let out = keccak_p800(encode_derive_state(nf_key, ctx_red));
    out[0..NF_BYTES].try_into().unwrap()
}

// --- AnchorSet ---

/// A sequence of 1..=MAX_ANCHORS distinct Anchor public keys.
pub struct AnchorSet<'a> {
    keys: Vec<&'a PublicKey>,
}

impl<'a> AnchorSet<'a> {
    pub fn new(keys: Vec<&'a PublicKey>) -> Result<Self, &'static str> {
        if keys.is_empty() || keys.len() > MAX_ANCHORS {
            return Err("VOLE-IHAT: Anchor Set must have between 1 and MAX_ANCHORS keys");
        }
        for u in 0..keys.len() {
            for v in (u + 1)..keys.len() {
                if keys[u].digest() == keys[v].digest() {
                    return Err("VOLE-IHAT: Anchor Set contains a key more than once");
                }
            }
        }
        Ok(Self { keys })
    }

    pub fn keys(&self) -> &[&'a PublicKey] {
        &self.keys
    }

    pub fn len(&self) -> usize {
        self.keys.len()
    }

    pub fn is_empty(&self) -> bool {
        self.keys.is_empty()
    }
}

fn find_issuer(anchors: &AnchorSet<'_>, t: &Commitment, s: &uov::Preimage) -> Result<usize, &'static str> {
    let mut idx = 0usize;
    let mut found = 0u64;
    for (u, pk) in anchors.keys().iter().enumerate() {
        let t_u = pk.eval(s);
        let mut diff = 0u64;
        for j in 0..uov::M {
            diff |= (t[j] ^ t_u[j]) as u64;
        }
        let matches = ct_is_zero_mask(diff);
        idx = (idx & !(matches as usize)) | (u & (matches as usize));
        found |= matches;
    }
    if found == 0 {
        return Err("VOLE-IHAT: invalid token");
    }
    Ok(idx)
}

// --- Shared Circuit Helpers ---

const SELECTOR_BYTES: usize = MAX_ANCHORS / 8; // 8

fn encode_selector(b: &mut [u8], i: usize) {
    debug_assert_eq!(b.len(), SELECTOR_BYTES);
    b.fill(0);
    for u in 0..MAX_ANCHORS {
        b[u / 8] |= (ct_eq_mask(u as u64, i as u64) as u8) & (1u8 << (u % 8));
    }
}

fn qs_add_bit_constraints<Q: QsBackend>(qs: &mut Q, num_bits: usize) {
    for i in 0..num_bits {
        let b = qs.get_witness_bit(i);
        qs.add_bit_constraint(b);
    }
}

fn qs_add_output_constraints<Q: QsBackend>(
    qs: &mut Q,
    out: &[Q::Bit<OUTPUT_DEGREE>],
    bytes: &[u8],
) {
    for i in 0..(8 * bytes.len()) {
        let pub_bit = (bytes[i / 8] >> (i % 8)) & 1;
        let diff = qs.bit_add_const(out[i], pub_bit);
        let v = qs.bit_to_val(diff);
        qs.add_constraint(v);
    }
}

fn qs_add_selector_constraints<Q: QsBackend>(
    qs: &mut Q,
    n: usize,
    wit_off_b: usize,
) -> [Q::Bit<1>; MAX_ANCHORS] {
    let b: [Q::Bit<1>; MAX_ANCHORS] = core::array::from_fn(|u| {
        let bit = qs.get_witness_bit(8 * wit_off_b + u);
        if u < n {
            qs.add_bit_constraint(bit);
        } else {
            let v = qs.bit_to_val(bit);
            qs.add_constraint(v);
        }
        bit
    });

    let mut prefix = b[0];
    for u in 0..(MAX_ANCHORS - 1) {
        let prod = qs.mul_bit_bit::<1, 1, 2>(prefix, b[u + 1]);
        let v = qs.bit_to_val(prod);
        qs.add_constraint(v);
        prefix = qs.bit_add(prefix, b[u + 1]);
    }

    let weight = qs.bit_add_const(prefix, 1);
    let v = qs.bit_to_val(weight);
    qs.add_constraint(v);
    b
}

fn qs_add_signature_constraint<Q: QsBackend>(
    qs: &mut Q,
    anchors: &[&PublicKey],
    b: &[Q::Bit<1>; MAX_ANCHORS],
    wit_off_s: usize,
    out: &[Q::Bit<OUTPUT_DEGREE>],
    chal2: &[u8; QS_CHALLENGE_BYTES],
    dst: &[u8],
) {
    let l = Combination::from_chal2(chal2, dst);
    let s: [Q::Val<1>; uov::N] =
        core::array::from_fn(|i| qs.load_witness_8_bits_and_combine(8 * (wit_off_s + i)));

    let mut lq = qs.const_val::<3>(Poly128::ZERO);
    for (u, pk) in anchors.iter().enumerate() {
        let lp = qs_eval_combined_public_map(qs, pk, &s, &l);
        let term = qs.mul_bit_val::<1, 2, 3>(b[u], lp);
        lq = qs.val_add(lq, term);
    }

    let mut lout = qs.const_val::<OUTPUT_DEGREE>(Poly128::ZERO);
    for k in 0..uov::M {
        let byte_k = qs_byte(qs, out, k);
        lout = qs.val_add(lout, qs.val_scale(l.coeff(k), byte_k));
    }

    let lq_lifted = qs.val_lift::<3, OUTPUT_DEGREE>(lq);
    let diff = qs.val_add(lout, lq_lifted);
    qs.add_constraint(diff);
}

struct RedeemInstance<'a> {
    anchors: &'a [&'a PublicKey],
    nf: Nullifier,
    ctx_iss: Context,
    ctx_red: Context,
    challenge_digest: ChallengeDigest,
}

fn hash_redeem_instance(hasher: &mut Shake, x: &RedeemInstance<'_>) {
    hasher.update(&(MAX_ANCHORS as u32).to_le_bytes());
    hasher.update(&(x.anchors.len() as u32).to_le_bytes());
    for pk in x.anchors {
        hasher.update(pk.digest());
    }
    hasher.update(&x.nf);
    hasher.update(&x.ctx_iss);
    hasher.update(&x.ctx_red);
    hasher.update(&x.challenge_digest);
}

// --- Standard (Bound) Issuance Relation ---

const ISSUE_WIT_OFF_R: usize = 0;
const ISSUE_WIT_OFF_CTX_RED: usize = ISSUE_WIT_OFF_R + R_BYTES;
const ISSUE_WIT_OFF_NF: usize = ISSUE_WIT_OFF_CTX_RED + CTX_BYTES;
const ISSUE_WIT_OFF_STATES: usize = ISSUE_WIT_OFF_NF + NF_BYTES;
const ISSUE_WITNESS_BYTES: usize = ISSUE_WIT_OFF_STATES + COMMITTED_STATES_BYTES; // 256
const ISSUE_WITNESS_BITS: usize = 8 * ISSUE_WITNESS_BYTES;
const ISSUE_QS_DEGREE: usize = KECCAK_QS_DEGREE; // 9

const COM_TO_WIT: InputMap = {
    let mut map = [-1i32; KP800_STATE_BYTES];
    let mut i = 0;
    while i < R_BYTES {
        map[COM_OFF_R + i] = (ISSUE_WIT_OFF_R + i) as i32;
        i += 1;
    }
    let mut i = 0;
    while i < CTX_BYTES {
        map[COM_OFF_CTX_RED + i] = (ISSUE_WIT_OFF_CTX_RED + i) as i32;
        i += 1;
    }
    let mut i = 0;
    while i < NF_BYTES {
        map[COM_OFF_NF + i] = (ISSUE_WIT_OFF_NF + i) as i32;
        i += 1;
    }
    map
};

struct IssueInstance {
    t: Commitment,
    ctx_iss: Context,
}

struct IssueRelation;

impl VoleithRelation for IssueRelation {
    type Instance<'a> = IssueInstance;

    const WITNESS_BYTES: usize = ISSUE_WITNESS_BYTES;
    const WITNESS_PREFIX_BYTES: usize = ISSUE_WITNESS_BYTES;
    const QS_DEGREE: usize = ISSUE_QS_DEGREE;
    const REUSE_CRT_WITNESS: bool = true;
    const DST: Dst = IHAT_ISSUE_PROOF_DST;

    fn hash_instance(hasher: &mut Shake, x: &Self::Instance<'_>) {
        hasher.update(&x.t);
        hasher.update(&x.ctx_iss);
    }

    fn constraints<Q: QsBackend>(
        qs: &mut Q,
        x: &Self::Instance<'_>,
        _chal2: &[u8; QS_CHALLENGE_BYTES],
    ) {
        qs_add_bit_constraints(qs, ISSUE_WITNESS_BITS);
        let pub_state = encode_com_state(&[0u8; NF_BYTES], &x.ctx_iss, &[0u8; CTX_BYTES], &[0u8; R_BYTES]);
        let s0 = qs_input(qs, &pub_state, &COM_TO_WIT);
        let out = qs_keccak(qs, s0, ISSUE_WIT_OFF_STATES, 8 * uov::M);
        qs_add_output_constraints(qs, &out, &x.t);
    }
}

const _: () = assert!(ISSUE_PROOF_BYTES == IssueRelation::LAYOUT.total_bytes);

pub fn encode_issue_witness(
    nf: &Nullifier,
    ctx_iss: &Context,
    ctx_red: &Context,
    r: &Opening,
) -> [u8; ISSUE_WITNESS_BYTES] {
    let mut w = [0u8; ISSUE_WITNESS_BYTES];
    w[ISSUE_WIT_OFF_R..ISSUE_WIT_OFF_R + R_BYTES].copy_from_slice(r);
    w[ISSUE_WIT_OFF_CTX_RED..ISSUE_WIT_OFF_CTX_RED + CTX_BYTES].copy_from_slice(ctx_red);
    w[ISSUE_WIT_OFF_NF..ISSUE_WIT_OFF_NF + NF_BYTES].copy_from_slice(nf);
    encode_committed_states(
        &mut w[ISSUE_WIT_OFF_STATES..ISSUE_WIT_OFF_STATES + COMMITTED_STATES_BYTES],
        encode_com_state(nf, ctx_iss, ctx_red, r),
    );
    w
}

// --- Standard (Bound) Redemption Relation ---

const REDEEM_WIT_OFF_R: usize = 0;
const REDEEM_WIT_OFF_S: usize = REDEEM_WIT_OFF_R + R_BYTES;
const REDEEM_WIT_OFF_STATES: usize = REDEEM_WIT_OFF_S + uov::N;
const REDEEM_WIT_OFF_B: usize = REDEEM_WIT_OFF_STATES + COMMITTED_STATES_BYTES;
const REDEEM_WITNESS_BYTES: usize = REDEEM_WIT_OFF_B + SELECTOR_BYTES; // 343
const REDEEM_QS_DEGREE: usize = KECCAK_QS_DEGREE; // 9

const REDEEM_COM_TO_WIT: InputMap = {
    let mut map = [-1i32; KP800_STATE_BYTES];
    let mut i = 0;
    while i < R_BYTES {
        map[COM_OFF_R + i] = (REDEEM_WIT_OFF_R + i) as i32;
        i += 1;
    }
    map
};

struct RedeemRelation;

impl VoleithRelation for RedeemRelation {
    type Instance<'a> = RedeemInstance<'a>;

    const WITNESS_BYTES: usize = REDEEM_WITNESS_BYTES;
    const WITNESS_PREFIX_BYTES: usize = REDEEM_WITNESS_BYTES;
    const QS_DEGREE: usize = REDEEM_QS_DEGREE;
    const REUSE_CRT_WITNESS: bool = true;
    const DST: Dst = IHAT_REDEEM_PROOF_DST;

    fn hash_instance(hasher: &mut Shake, x: &Self::Instance<'_>) {
        hash_redeem_instance(hasher, x);
    }

    fn constraints<Q: QsBackend>(
        qs: &mut Q,
        x: &Self::Instance<'_>,
        chal2: &[u8; QS_CHALLENGE_BYTES],
    ) {
        qs_add_bit_constraints(qs, 8 * REDEEM_WIT_OFF_B);
        let b = qs_add_selector_constraints(qs, x.anchors.len(), REDEEM_WIT_OFF_B);
        let pub_state = encode_com_state(&x.nf, &x.ctx_iss, &x.ctx_red, &[0u8; R_BYTES]);
        let s0 = qs_input(qs, &pub_state, &REDEEM_COM_TO_WIT);
        let out = qs_keccak(qs, s0, REDEEM_WIT_OFF_STATES, KP800_STATE_BITS);
        qs_add_signature_constraint(
            qs,
            x.anchors,
            &b,
            REDEEM_WIT_OFF_S,
            &out,
            chal2,
            &IHAT_REDEEM_COMBINE_DST,
        );
    }
}

const _: () = assert!(REDEEM_PROOF_BYTES == RedeemRelation::LAYOUT.total_bytes);

pub fn encode_redeem_witness(
    nf: &Nullifier,
    ctx_iss: &Context,
    ctx_red: &Context,
    r: &Opening,
    s: &uov::Preimage,
    issuer_idx: usize,
) -> [u8; REDEEM_WITNESS_BYTES] {
    let mut w = [0u8; REDEEM_WITNESS_BYTES];
    w[REDEEM_WIT_OFF_R..REDEEM_WIT_OFF_R + R_BYTES].copy_from_slice(r);
    w[REDEEM_WIT_OFF_S..REDEEM_WIT_OFF_S + uov::N].copy_from_slice(s);
    encode_committed_states(
        &mut w[REDEEM_WIT_OFF_STATES..REDEEM_WIT_OFF_STATES + COMMITTED_STATES_BYTES],
        encode_com_state(nf, ctx_iss, ctx_red, r),
    );
    encode_selector(&mut w[REDEEM_WIT_OFF_B..REDEEM_WIT_OFF_B + SELECTOR_BYTES], issuer_idx);
    w
}

// --- Unbound Issuance Relation ---

const UNBOUND_ISSUE_WIT_OFF_R: usize = 0;
const UNBOUND_ISSUE_WIT_OFF_NF_KEY: usize = UNBOUND_ISSUE_WIT_OFF_R + R_BYTES;
const UNBOUND_ISSUE_WIT_OFF_STATES: usize = UNBOUND_ISSUE_WIT_OFF_NF_KEY + NF_KEY_BYTES;
const UNBOUND_ISSUE_WITNESS_BYTES: usize = UNBOUND_ISSUE_WIT_OFF_STATES + COMMITTED_STATES_BYTES; // 232
const UNBOUND_ISSUE_WITNESS_BITS: usize = 8 * UNBOUND_ISSUE_WITNESS_BYTES;
const UNBOUND_ISSUE_QS_DEGREE: usize = KECCAK_QS_DEGREE; // 9

const UNBOUND_COM_TO_WIT: InputMap = {
    let mut map = [-1i32; KP800_STATE_BYTES];
    let mut i = 0;
    while i < R_BYTES {
        map[UNBOUND_COM_OFF_R + i] = (UNBOUND_ISSUE_WIT_OFF_R + i) as i32;
        i += 1;
    }
    let mut i = 0;
    while i < NF_KEY_BYTES {
        map[UNBOUND_COM_OFF_NF_KEY + i] = (UNBOUND_ISSUE_WIT_OFF_NF_KEY + i) as i32;
        i += 1;
    }
    map
};

struct UnboundIssueRelation;

impl VoleithRelation for UnboundIssueRelation {
    type Instance<'a> = IssueInstance;

    const WITNESS_BYTES: usize = UNBOUND_ISSUE_WITNESS_BYTES;
    const WITNESS_PREFIX_BYTES: usize = UNBOUND_ISSUE_WITNESS_BYTES;
    const QS_DEGREE: usize = UNBOUND_ISSUE_QS_DEGREE;
    const REUSE_CRT_WITNESS: bool = true;
    const DST: Dst = UNBOUND_IHAT_ISSUE_PROOF_DST;

    fn hash_instance(hasher: &mut Shake, x: &Self::Instance<'_>) {
        hasher.update(&x.t);
        hasher.update(&x.ctx_iss);
    }

    fn constraints<Q: QsBackend>(
        qs: &mut Q,
        x: &Self::Instance<'_>,
        _chal2: &[u8; QS_CHALLENGE_BYTES],
    ) {
        qs_add_bit_constraints(qs, UNBOUND_ISSUE_WITNESS_BITS);
        let pub_state = encode_unbound_com_state(&[0u8; NF_KEY_BYTES], &x.ctx_iss, &[0u8; R_BYTES]);
        let s0 = qs_input(qs, &pub_state, &UNBOUND_COM_TO_WIT);
        let out = qs_keccak(qs, s0, UNBOUND_ISSUE_WIT_OFF_STATES, 8 * uov::M);
        qs_add_output_constraints(qs, &out, &x.t);
    }
}

const _: () = assert!(UNBOUND_ISSUE_PROOF_BYTES == UnboundIssueRelation::LAYOUT.total_bytes);

pub fn encode_unbound_issue_witness(
    nf_key: &NfKey,
    ctx_iss: &Context,
    r: &Opening,
) -> [u8; UNBOUND_ISSUE_WITNESS_BYTES] {
    let mut w = [0u8; UNBOUND_ISSUE_WITNESS_BYTES];
    w[UNBOUND_ISSUE_WIT_OFF_R..UNBOUND_ISSUE_WIT_OFF_R + R_BYTES].copy_from_slice(r);
    w[UNBOUND_ISSUE_WIT_OFF_NF_KEY..UNBOUND_ISSUE_WIT_OFF_NF_KEY + NF_KEY_BYTES]
        .copy_from_slice(nf_key);
    encode_committed_states(
        &mut w[UNBOUND_ISSUE_WIT_OFF_STATES..UNBOUND_ISSUE_WIT_OFF_STATES + COMMITTED_STATES_BYTES],
        encode_unbound_com_state(nf_key, ctx_iss, r),
    );
    w
}

// --- Unbound Redemption Relation ---

const UNBOUND_REDEEM_WIT_OFF_R: usize = 0;
const UNBOUND_REDEEM_WIT_OFF_NF_KEY: usize = UNBOUND_REDEEM_WIT_OFF_R + R_BYTES;
const UNBOUND_REDEEM_WIT_OFF_S: usize = UNBOUND_REDEEM_WIT_OFF_NF_KEY + NF_KEY_BYTES;
const UNBOUND_REDEEM_WIT_OFF_COM_STATES: usize = UNBOUND_REDEEM_WIT_OFF_S + uov::N;
const UNBOUND_REDEEM_WIT_OFF_DERIVE_STATES: usize =
    UNBOUND_REDEEM_WIT_OFF_COM_STATES + COMMITTED_STATES_BYTES;
const UNBOUND_REDEEM_WIT_OFF_B: usize =
    UNBOUND_REDEEM_WIT_OFF_DERIVE_STATES + COMMITTED_STATES_BYTES;
const UNBOUND_REDEEM_WITNESS_BYTES: usize = UNBOUND_REDEEM_WIT_OFF_B + SELECTOR_BYTES; // 559
const UNBOUND_REDEEM_QS_DEGREE: usize = KECCAK_QS_DEGREE; // 9

const UNBOUND_REDEEM_COM_TO_WIT: InputMap = {
    let mut map = [-1i32; KP800_STATE_BYTES];
    let mut i = 0;
    while i < R_BYTES {
        map[UNBOUND_COM_OFF_R + i] = (UNBOUND_REDEEM_WIT_OFF_R + i) as i32;
        i += 1;
    }
    let mut i = 0;
    while i < NF_KEY_BYTES {
        map[UNBOUND_COM_OFF_NF_KEY + i] = (UNBOUND_REDEEM_WIT_OFF_NF_KEY + i) as i32;
        i += 1;
    }
    map
};

const UNBOUND_REDEEM_DERIVE_TO_WIT: InputMap = {
    let mut map = [-1i32; KP800_STATE_BYTES];
    let mut i = 0;
    while i < NF_KEY_BYTES {
        map[DERIVE_OFF_NF_KEY + i] = (UNBOUND_REDEEM_WIT_OFF_NF_KEY + i) as i32;
        i += 1;
    }
    map
};

struct UnboundRedeemRelation;

impl VoleithRelation for UnboundRedeemRelation {
    type Instance<'a> = RedeemInstance<'a>;

    const WITNESS_BYTES: usize = UNBOUND_REDEEM_WITNESS_BYTES;
    const WITNESS_PREFIX_BYTES: usize = UNBOUND_REDEEM_WITNESS_BYTES;
    const QS_DEGREE: usize = UNBOUND_REDEEM_QS_DEGREE;
    const REUSE_CRT_WITNESS: bool = true;
    const DST: Dst = UNBOUND_IHAT_REDEEM_PROOF_DST;

    fn hash_instance(hasher: &mut Shake, x: &Self::Instance<'_>) {
        hash_redeem_instance(hasher, x);
    }

    fn constraints<Q: QsBackend>(
        qs: &mut Q,
        x: &Self::Instance<'_>,
        chal2: &[u8; QS_CHALLENGE_BYTES],
    ) {
        qs_add_bit_constraints(qs, 8 * UNBOUND_REDEEM_WIT_OFF_B);
        let b = qs_add_selector_constraints(qs, x.anchors.len(), UNBOUND_REDEEM_WIT_OFF_B);

        let com_pub = encode_unbound_com_state(&[0u8; NF_KEY_BYTES], &x.ctx_iss, &[0u8; R_BYTES]);
        let com_s0 = qs_input(qs, &com_pub, &UNBOUND_REDEEM_COM_TO_WIT);
        let com_out = qs_keccak(qs, com_s0, UNBOUND_REDEEM_WIT_OFF_COM_STATES, KP800_STATE_BITS);

        let derive_pub = encode_derive_state(&[0u8; NF_KEY_BYTES], &x.ctx_red);
        let derive_s0 = qs_input(qs, &derive_pub, &UNBOUND_REDEEM_DERIVE_TO_WIT);
        let derive_out = qs_keccak(qs, derive_s0, UNBOUND_REDEEM_WIT_OFF_DERIVE_STATES, 8 * NF_BYTES);

        qs_add_output_constraints(qs, &derive_out, &x.nf);
        qs_add_signature_constraint(
            qs,
            x.anchors,
            &b,
            UNBOUND_REDEEM_WIT_OFF_S,
            &com_out,
            chal2,
            &UNBOUND_IHAT_REDEEM_COMBINE_DST,
        );
    }
}

const _: () = assert!(UNBOUND_REDEEM_PROOF_BYTES == UnboundRedeemRelation::LAYOUT.total_bytes);

pub fn encode_unbound_redeem_witness(
    nf_key: &NfKey,
    ctx_iss: &Context,
    ctx_red: &Context,
    r: &Opening,
    s: &uov::Preimage,
    issuer_idx: usize,
) -> [u8; UNBOUND_REDEEM_WITNESS_BYTES] {
    let mut w = [0u8; UNBOUND_REDEEM_WITNESS_BYTES];
    w[UNBOUND_REDEEM_WIT_OFF_R..UNBOUND_REDEEM_WIT_OFF_R + R_BYTES].copy_from_slice(r);
    w[UNBOUND_REDEEM_WIT_OFF_NF_KEY..UNBOUND_REDEEM_WIT_OFF_NF_KEY + NF_KEY_BYTES]
        .copy_from_slice(nf_key);
    w[UNBOUND_REDEEM_WIT_OFF_S..UNBOUND_REDEEM_WIT_OFF_S + uov::N].copy_from_slice(s);
    encode_committed_states(
        &mut w[UNBOUND_REDEEM_WIT_OFF_COM_STATES
            ..UNBOUND_REDEEM_WIT_OFF_COM_STATES + COMMITTED_STATES_BYTES],
        encode_unbound_com_state(nf_key, ctx_iss, r),
    );
    encode_committed_states(
        &mut w[UNBOUND_REDEEM_WIT_OFF_DERIVE_STATES
            ..UNBOUND_REDEEM_WIT_OFF_DERIVE_STATES + COMMITTED_STATES_BYTES],
        encode_derive_state(nf_key, ctx_red),
    );
    encode_selector(
        &mut w[UNBOUND_REDEEM_WIT_OFF_B..UNBOUND_REDEEM_WIT_OFF_B + SELECTOR_BYTES],
        issuer_idx,
    );
    w
}

// --- Public API (Bound Tokens) ---

pub struct PendingToken {
    nf: Nullifier,
    r: Opening,
    t: Commitment,
}

impl PendingToken {
    pub const BYTES: usize = NF_BYTES + R_BYTES + uov::M;

    pub fn nf(&self) -> &Nullifier {
        &self.nf
    }

    pub fn r(&self) -> &Opening {
        &self.r
    }

    pub fn to_bytes(&self) -> [u8; Self::BYTES] {
        let mut out = [0u8; Self::BYTES];
        out[0..NF_BYTES].copy_from_slice(&self.nf);
        out[NF_BYTES..NF_BYTES + R_BYTES].copy_from_slice(&self.r);
        out[NF_BYTES + R_BYTES..].copy_from_slice(&self.t);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != Self::BYTES {
            return None;
        }
        Some(Self {
            nf: bytes[0..NF_BYTES].try_into().ok()?,
            r: bytes[NF_BYTES..NF_BYTES + R_BYTES].try_into().ok()?,
            t: bytes[NF_BYTES + R_BYTES..].try_into().ok()?,
        })
    }

    pub fn finalize_issue(self, pk: &PublicKey, response: &IssueResponse) -> Option<Token> {
        if pk.eval(response) != self.t {
            return None;
        }
        Some(Token {
            nf: self.nf,
            r: self.r,
            s: *response,
        })
    }
}

impl Drop for PendingToken {
    fn drop(&mut self) {
        self.nf.zeroize();
        self.r.zeroize();
        self.t.zeroize();
    }
}

pub struct Token {
    nf: Nullifier,
    r: Opening,
    s: uov::Preimage,
}

impl Token {
    pub const BYTES: usize = NF_BYTES + R_BYTES + uov::N;

    pub fn nf(&self) -> &Nullifier {
        &self.nf
    }

    pub fn r(&self) -> &Opening {
        &self.r
    }

    pub fn s(&self) -> &uov::Preimage {
        &self.s
    }

    pub fn verify(&self, pk: &PublicKey, ctx_iss: &Context, ctx_red: &Context) -> bool {
        pk.eval(&self.s) == commit(&self.nf, ctx_iss, ctx_red, &self.r)
    }

    pub fn to_bytes(&self) -> [u8; Self::BYTES] {
        let mut out = [0u8; Self::BYTES];
        out[0..NF_BYTES].copy_from_slice(&self.nf);
        out[NF_BYTES..NF_BYTES + R_BYTES].copy_from_slice(&self.r);
        out[NF_BYTES + R_BYTES..].copy_from_slice(&self.s);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != Self::BYTES {
            return None;
        }
        Some(Self {
            nf: bytes[0..NF_BYTES].try_into().ok()?,
            r: bytes[NF_BYTES..NF_BYTES + R_BYTES].try_into().ok()?,
            s: bytes[NF_BYTES + R_BYTES..].try_into().ok()?,
        })
    }

    pub fn redeem_request(
        self,
        anchors: &AnchorSet<'_>,
        ctx_iss: &Context,
        ctx_red: &Context,
        challenge_digest: &ChallengeDigest,
    ) -> Result<Box<RedeemRequest>, &'static str> {
        let mut seed = [0u8; SEED_BYTES];
        getrandom::getrandom(&mut seed).expect("OS RNG failed");
        self.redeem_request_with_seed(anchors, ctx_iss, ctx_red, challenge_digest, &seed)
    }

    pub fn redeem_request_with_seed(
        self,
        anchors: &AnchorSet<'_>,
        ctx_iss: &Context,
        ctx_red: &Context,
        challenge_digest: &ChallengeDigest,
        seed: &Seed,
    ) -> Result<Box<RedeemRequest>, &'static str> {
        let i = find_issuer(anchors, &commit(&self.nf, ctx_iss, ctx_red, &self.r), &self.s)?;
        let mut xof = Shake::new_128();
        xof.update(&IHAT_REDEEM_SEED_DST);
        xof.update(seed);
        let rho: ProveSeed = xof.finalize_array();

        let witness = encode_redeem_witness(&self.nf, ctx_iss, ctx_red, &self.r, &self.s, i);
        let mut req = Box::new([0u8; REDEEM_REQUEST_BYTES]);
        req[0..NF_BYTES].copy_from_slice(&self.nf);
        let inst = RedeemInstance {
            anchors: anchors.keys(),
            nf: self.nf,
            ctx_iss: *ctx_iss,
            ctx_red: *ctx_red,
            challenge_digest: *challenge_digest,
        };
        voleith_prove::<RedeemRelation, REDEEM_QS_DEGREE>(
            &mut req[NF_BYTES..],
            &witness,
            &inst,
            &rho,
        );
        Ok(req)
    }
}

impl Drop for Token {
    fn drop(&mut self) {
        self.nf.zeroize();
        self.r.zeroize();
        self.s.zeroize();
    }
}

pub struct IssueRequestResult {
    pub pending_token: PendingToken,
    pub request: Box<IssueRequest>,
}

pub fn issue_request_with_seed(
    ctx_iss: &Context,
    ctx_red: &Context,
    seed: &Seed,
) -> IssueRequestResult {
    let mut xof = Shake::new_128();
    xof.update(&IHAT_ISSUE_SEED_DST);
    xof.update(seed);
    let mut nf = [0u8; NF_BYTES];
    let mut r = [0u8; R_BYTES];
    let mut rho = [0u8; SECPAR_BYTES];
    xof.squeeze(&mut nf);
    xof.squeeze(&mut r);
    xof.squeeze(&mut rho);

    let t = commit(&nf, ctx_iss, ctx_red, &r);
    let witness = encode_issue_witness(&nf, ctx_iss, ctx_red, &r);
    let mut req = Box::new([0u8; ISSUE_REQUEST_BYTES]);
    req[0..uov::M].copy_from_slice(&t);
    let inst = IssueInstance {
        t,
        ctx_iss: *ctx_iss,
    };
    voleith_prove::<IssueRelation, ISSUE_QS_DEGREE>(&mut req[uov::M..], &witness, &inst, &rho);

    IssueRequestResult {
        pending_token: PendingToken { nf, r, t },
        request: req,
    }
}

pub fn issue_request(ctx_iss: &Context, ctx_red: &Context) -> IssueRequestResult {
    let mut seed = [0u8; SEED_BYTES];
    getrandom::getrandom(&mut seed).expect("OS RNG failed");
    issue_request_with_seed(ctx_iss, ctx_red, &seed)
}

pub fn issue_response(
    sk: &uov::SecretKey,
    request: &IssueRequest,
    ctx_iss: &Context,
) -> Option<IssueResponse> {
    let t: Commitment = request[0..uov::M].try_into().unwrap();
    let inst = IssueInstance {
        t,
        ctx_iss: *ctx_iss,
    };
    if !voleith_verify::<IssueRelation, ISSUE_QS_DEGREE>(&request[uov::M..], &inst) {
        return None;
    }
    Some(sk.derive_preimage(&t))
}

pub fn finalize_redeem(
    anchors: &AnchorSet<'_>,
    request: &RedeemRequest,
    ctx_iss: &Context,
    ctx_red: &Context,
    challenge_digest: &ChallengeDigest,
) -> Option<Nullifier> {
    let nf: Nullifier = request[0..NF_BYTES].try_into().unwrap();
    let inst = RedeemInstance {
        anchors: anchors.keys(),
        nf,
        ctx_iss: *ctx_iss,
        ctx_red: *ctx_red,
        challenge_digest: *challenge_digest,
    };
    if !voleith_verify::<RedeemRelation, REDEEM_QS_DEGREE>(&request[NF_BYTES..], &inst) {
        return None;
    }
    Some(nf)
}

// --- Public API (Unbound Tokens) ---

pub struct PendingUnboundToken {
    nf_key: NfKey,
    r: Opening,
    t: Commitment,
}

impl PendingUnboundToken {
    pub const BYTES: usize = NF_KEY_BYTES + R_BYTES + uov::M;

    pub fn nf_key(&self) -> &NfKey {
        &self.nf_key
    }

    pub fn r(&self) -> &Opening {
        &self.r
    }

    pub fn to_bytes(&self) -> [u8; Self::BYTES] {
        let mut out = [0u8; Self::BYTES];
        out[0..NF_KEY_BYTES].copy_from_slice(&self.nf_key);
        out[NF_KEY_BYTES..NF_KEY_BYTES + R_BYTES].copy_from_slice(&self.r);
        out[NF_KEY_BYTES + R_BYTES..].copy_from_slice(&self.t);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != Self::BYTES {
            return None;
        }
        Some(Self {
            nf_key: bytes[0..NF_KEY_BYTES].try_into().ok()?,
            r: bytes[NF_KEY_BYTES..NF_KEY_BYTES + R_BYTES].try_into().ok()?,
            t: bytes[NF_KEY_BYTES + R_BYTES..].try_into().ok()?,
        })
    }

    pub fn finalize_issue(
        self,
        pk: &PublicKey,
        response: &IssueResponse,
    ) -> Option<UnboundToken> {
        if pk.eval(response) != self.t {
            return None;
        }
        Some(UnboundToken {
            nf_key: self.nf_key,
            r: self.r,
            s: *response,
        })
    }
}

impl Drop for PendingUnboundToken {
    fn drop(&mut self) {
        self.nf_key.zeroize();
        self.r.zeroize();
        self.t.zeroize();
    }
}

pub struct UnboundToken {
    nf_key: NfKey,
    r: Opening,
    s: uov::Preimage,
}

impl UnboundToken {
    pub const BYTES: usize = NF_KEY_BYTES + R_BYTES + uov::N;

    pub fn nf_key(&self) -> &NfKey {
        &self.nf_key
    }

    pub fn r(&self) -> &Opening {
        &self.r
    }

    pub fn s(&self) -> &uov::Preimage {
        &self.s
    }

    pub fn verify(&self, pk: &PublicKey, ctx_iss: &Context) -> bool {
        pk.eval(&self.s) == unbound_commit(&self.nf_key, ctx_iss, &self.r)
    }

    pub fn to_bytes(&self) -> [u8; Self::BYTES] {
        let mut out = [0u8; Self::BYTES];
        out[0..NF_KEY_BYTES].copy_from_slice(&self.nf_key);
        out[NF_KEY_BYTES..NF_KEY_BYTES + R_BYTES].copy_from_slice(&self.r);
        out[NF_KEY_BYTES + R_BYTES..].copy_from_slice(&self.s);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != Self::BYTES {
            return None;
        }
        Some(Self {
            nf_key: bytes[0..NF_KEY_BYTES].try_into().ok()?,
            r: bytes[NF_KEY_BYTES..NF_KEY_BYTES + R_BYTES].try_into().ok()?,
            s: bytes[NF_KEY_BYTES + R_BYTES..].try_into().ok()?,
        })
    }

    pub fn redeem_request(
        &self,
        anchors: &AnchorSet<'_>,
        ctx_iss: &Context,
        ctx_red: &Context,
        challenge_digest: &ChallengeDigest,
    ) -> Result<Box<UnboundRedeemRequest>, &'static str> {
        let mut seed = [0u8; SEED_BYTES];
        getrandom::getrandom(&mut seed).expect("OS RNG failed");
        self.redeem_request_with_seed(anchors, ctx_iss, ctx_red, challenge_digest, &seed)
    }

    pub fn redeem_request_with_seed(
        &self,
        anchors: &AnchorSet<'_>,
        ctx_iss: &Context,
        ctx_red: &Context,
        challenge_digest: &ChallengeDigest,
        seed: &Seed,
    ) -> Result<Box<UnboundRedeemRequest>, &'static str> {
        let i = find_issuer(
            anchors,
            &unbound_commit(&self.nf_key, ctx_iss, &self.r),
            &self.s,
        )?;
        let nf = derive(&self.nf_key, ctx_red);

        let mut xof = Shake::new_128();
        xof.update(&UNBOUND_IHAT_REDEEM_SEED_DST);
        xof.update(seed);
        let rho: ProveSeed = xof.finalize_array();

        let witness = encode_unbound_redeem_witness(
            &self.nf_key,
            ctx_iss,
            ctx_red,
            &self.r,
            &self.s,
            i,
        );
        let mut req = Box::new([0u8; UNBOUND_REDEEM_REQUEST_BYTES]);
        req[0..NF_BYTES].copy_from_slice(&nf);
        let inst = RedeemInstance {
            anchors: anchors.keys(),
            nf,
            ctx_iss: *ctx_iss,
            ctx_red: *ctx_red,
            challenge_digest: *challenge_digest,
        };
        voleith_prove::<UnboundRedeemRelation, UNBOUND_REDEEM_QS_DEGREE>(
            &mut req[NF_BYTES..],
            &witness,
            &inst,
            &rho,
        );
        Ok(req)
    }
}

impl Drop for UnboundToken {
    fn drop(&mut self) {
        self.nf_key.zeroize();
        self.r.zeroize();
        self.s.zeroize();
    }
}

pub struct UnboundIssueRequestResult {
    pub pending_token: PendingUnboundToken,
    pub request: Box<UnboundIssueRequest>,
}

pub fn unbound_issue_request_with_seed(
    ctx_iss: &Context,
    seed: &Seed,
) -> UnboundIssueRequestResult {
    let mut xof = Shake::new_128();
    xof.update(&UNBOUND_IHAT_ISSUE_SEED_DST);
    xof.update(seed);
    let mut nf_key = [0u8; NF_KEY_BYTES];
    let mut r = [0u8; R_BYTES];
    let mut rho = [0u8; SECPAR_BYTES];
    xof.squeeze(&mut nf_key);
    xof.squeeze(&mut r);
    xof.squeeze(&mut rho);

    let t = unbound_commit(&nf_key, ctx_iss, &r);
    let witness = encode_unbound_issue_witness(&nf_key, ctx_iss, &r);
    let mut req = Box::new([0u8; UNBOUND_ISSUE_REQUEST_BYTES]);
    req[0..uov::M].copy_from_slice(&t);
    let inst = IssueInstance {
        t,
        ctx_iss: *ctx_iss,
    };
    voleith_prove::<UnboundIssueRelation, UNBOUND_ISSUE_QS_DEGREE>(
        &mut req[uov::M..],
        &witness,
        &inst,
        &rho,
    );

    UnboundIssueRequestResult {
        pending_token: PendingUnboundToken { nf_key, r, t },
        request: req,
    }
}

pub fn unbound_issue_request(ctx_iss: &Context) -> UnboundIssueRequestResult {
    let mut seed = [0u8; SEED_BYTES];
    getrandom::getrandom(&mut seed).expect("OS RNG failed");
    unbound_issue_request_with_seed(ctx_iss, &seed)
}

pub fn unbound_issue_response(
    sk: &uov::SecretKey,
    request: &UnboundIssueRequest,
    ctx_iss: &Context,
) -> Option<IssueResponse> {
    let t: Commitment = request[0..uov::M].try_into().unwrap();
    let inst = IssueInstance {
        t,
        ctx_iss: *ctx_iss,
    };
    if !voleith_verify::<UnboundIssueRelation, UNBOUND_ISSUE_QS_DEGREE>(&request[uov::M..], &inst) {
        return None;
    }
    Some(sk.derive_preimage(&t))
}

pub fn unbound_finalize_redeem(
    anchors: &AnchorSet<'_>,
    request: &UnboundRedeemRequest,
    ctx_iss: &Context,
    ctx_red: &Context,
    challenge_digest: &ChallengeDigest,
) -> Option<Nullifier> {
    let nf: Nullifier = request[0..NF_BYTES].try_into().unwrap();
    let inst = RedeemInstance {
        anchors: anchors.keys(),
        nf,
        ctx_iss: *ctx_iss,
        ctx_red: *ctx_red,
        challenge_digest: *challenge_digest,
    };
    if !voleith_verify::<UnboundRedeemRelation, UNBOUND_REDEEM_QS_DEGREE>(
        &request[NF_BYTES..],
        &inst,
    ) {
        return None;
    }
    Some(nf)
}
