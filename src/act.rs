//! VOLE-ACT, a post-quantum Anonymous Credit Token protocol.

use zeroize::Zeroize;

use crate::crt_tables::SECPAR_BYTES;
use crate::dst::{
    Dst, ACT_COM_DST, ACT_ISSUE_PROOF_DST, ACT_ISSUE_SEED_DST, ACT_SPEND_COMBINE_DST,
    ACT_SPEND_PROOF_DST, ACT_SPEND_SEED_DST, ACT_TAG_DST, ACT_VERSION, DST_BYTES,
};
use crate::gf::Poly128;
use crate::keccak::{
    encode_committed_states, keccak_p800, qs_byte, qs_input, qs_keccak, InputMap, Kp800State,
    COMMITTED_STATES_BYTES, KECCAK_QS_DEGREE, KP800_STATE_BYTES, OUTPUT_DEGREE,
};
use crate::shake::Shake;
use crate::uov::{self, qs_eval_combined_public_map, Combination, PublicKey};
use crate::voleith::quicksilver::{QsBackend, QS_CHALLENGE_BYTES};
use crate::voleith::{voleith_prove, voleith_verify, ProveSeed, VoleithRelation};

pub const VERSION: u8 = ACT_VERSION;

pub type Credits = u64;
pub const CREDIT_BYTES: usize = 8;
const CREDIT_BITS: usize = 8 * CREDIT_BYTES;

pub const NF_BYTES: usize = 24;
pub const CTX_BYTES: usize = 16;
pub const R_BYTES: usize = 16;
pub const COMMITMENT_BYTES: usize = 32;
pub const SEED_BYTES: usize = 32;

pub const ISSUE_PROOF_BYTES: usize = 7000;
pub const ISSUE_REQUEST_BYTES: usize = COMMITMENT_BYTES + ISSUE_PROOF_BYTES;
pub const SPEND_PROOF_BYTES: usize = 17319;
pub const SPEND_REQUEST_BYTES: usize =
    NF_BYTES + CREDIT_BYTES + COMMITMENT_BYTES + SPEND_PROOF_BYTES;
pub const SPEND_RESPONSE_BYTES: usize = CREDIT_BYTES + uov::N;

pub type Nullifier = [u8; NF_BYTES];
pub type Context = [u8; CTX_BYTES];
pub type Opening = [u8; R_BYTES];
pub type Commitment = [u8; COMMITMENT_BYTES];
pub type Seed = [u8; SEED_BYTES];

pub type IssueRequest = [u8; ISSUE_REQUEST_BYTES];
pub type IssueResponse = uov::Preimage;
pub type SpendRequest = [u8; SPEND_REQUEST_BYTES];
pub type SpendResponse = [u8; SPEND_RESPONSE_BYTES];

// --- Commitments & Tags ---

const COM_OFF_R: usize = DST_BYTES;
const COM_OFF_CTX: usize = COM_OFF_R + 25;
const COM_OFF_T: usize = COM_OFF_CTX + CTX_BYTES;
const COM_OFF_NF: usize = COM_OFF_T + CREDIT_BYTES;

fn encode_com_state(nf: &Nullifier, ctx_iss: &Context, t: Credits, r: &Opening) -> Kp800State {
    let mut state = [0u8; KP800_STATE_BYTES];
    state[0..DST_BYTES].copy_from_slice(&ACT_COM_DST);
    state[COM_OFF_R..COM_OFF_R + R_BYTES].copy_from_slice(r);
    state[COM_OFF_CTX..COM_OFF_CTX + CTX_BYTES].copy_from_slice(ctx_iss);
    state[COM_OFF_T..COM_OFF_T + CREDIT_BYTES].copy_from_slice(&t.to_le_bytes());
    state[COM_OFF_NF..COM_OFF_NF + NF_BYTES].copy_from_slice(nf);
    state
}

pub fn commit(nf: &Nullifier, ctx_iss: &Context, t: Credits, r: &Opening) -> Commitment {
    let out = keccak_p800(encode_com_state(nf, ctx_iss, t, r));
    out[0..COMMITMENT_BYTES].try_into().unwrap()
}

const TAG_OFF_C: usize = DST_BYTES + 25;
const TAG_OFF_X: usize = TAG_OFF_C + COMMITMENT_BYTES;

fn encode_tag_state(c: &Commitment, x: Credits) -> Kp800State {
    let mut state = [0u8; KP800_STATE_BYTES];
    state[0..DST_BYTES].copy_from_slice(&ACT_TAG_DST);
    state[TAG_OFF_C..TAG_OFF_C + COMMITMENT_BYTES].copy_from_slice(c);
    state[TAG_OFF_X..TAG_OFF_X + CREDIT_BYTES].copy_from_slice(&x.to_le_bytes());
    state
}

pub fn tag(c: &Commitment, x: Credits) -> uov::Target {
    let out = keccak_p800(encode_tag_state(c, x));
    out[0..uov::M].try_into().unwrap()
}

// --- Issuance Relation ---

const ISSUE_WIT_OFF_R: usize = 0;
const ISSUE_WIT_OFF_NF: usize = ISSUE_WIT_OFF_R + R_BYTES;
const ISSUE_WIT_OFF_STATES: usize = ISSUE_WIT_OFF_NF + NF_BYTES;
const ISSUE_WITNESS_BYTES: usize = ISSUE_WIT_OFF_STATES + COMMITTED_STATES_BYTES; // 240
const ISSUE_WITNESS_BITS: usize = 8 * ISSUE_WITNESS_BYTES;
const ISSUE_QS_DEGREE: usize = KECCAK_QS_DEGREE; // 9

const ISSUE_COM_TO_WIT: InputMap = {
    let mut map = [-1i32; KP800_STATE_BYTES];
    let mut i = 0;
    while i < R_BYTES {
        map[COM_OFF_R + i] = (ISSUE_WIT_OFF_R + i) as i32;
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
    c: Commitment,
    t_init: Credits,
    ctx_iss: Context,
}

struct IssueRelation;

impl VoleithRelation for IssueRelation {
    type Instance<'a> = IssueInstance;

    const WITNESS_BYTES: usize = ISSUE_WITNESS_BYTES;
    const WITNESS_PREFIX_BYTES: usize = ISSUE_WITNESS_BYTES;
    const QS_DEGREE: usize = ISSUE_QS_DEGREE;
    const REUSE_CRT_WITNESS: bool = true;
    const DST: Dst = ACT_ISSUE_PROOF_DST;

    fn hash_instance(hasher: &mut Shake, x: &Self::Instance<'_>) {
        hasher.update(&x.c);
        hasher.update(&x.t_init.to_le_bytes());
        hasher.update(&x.ctx_iss);
    }

    fn constraints<Q: QsBackend>(
        qs: &mut Q,
        x: &Self::Instance<'_>,
        _chal2: &[u8; QS_CHALLENGE_BYTES],
    ) {
        for i in 0..ISSUE_WITNESS_BITS {
            let b = qs.get_witness_bit(i);
            qs.add_bit_constraint(b);
        }

        let pub_state = encode_com_state(&[0u8; NF_BYTES], &x.ctx_iss, x.t_init, &[0u8; R_BYTES]);
        let s0 = qs_input(qs, &pub_state, &ISSUE_COM_TO_WIT);
        let out = qs_keccak(qs, s0, ISSUE_WIT_OFF_STATES, 8 * COMMITMENT_BYTES);

        for i in 0..(8 * COMMITMENT_BYTES) {
            let pub_bit = (x.c[i / 8] >> (i % 8)) & 1;
            let diff = qs.bit_add_const(out[i], pub_bit);
            let v = qs.bit_to_val(diff);
            qs.add_constraint(v);
        }
    }
}

const _: () = assert!(ISSUE_PROOF_BYTES == IssueRelation::LAYOUT.total_bytes);

pub fn encode_issue_witness(
    nf: &Nullifier,
    ctx_iss: &Context,
    t_init: Credits,
    r: &Opening,
) -> [u8; ISSUE_WITNESS_BYTES] {
    let mut w = [0u8; ISSUE_WITNESS_BYTES];
    w[ISSUE_WIT_OFF_R..ISSUE_WIT_OFF_R + R_BYTES].copy_from_slice(r);
    w[ISSUE_WIT_OFF_NF..ISSUE_WIT_OFF_NF + NF_BYTES].copy_from_slice(nf);
    encode_committed_states(
        &mut w[ISSUE_WIT_OFF_STATES..ISSUE_WIT_OFF_STATES + COMMITTED_STATES_BYTES],
        encode_com_state(nf, ctx_iss, t_init, r),
    );
    w
}

// --- Spend Relation ---

const SPEND_WIT_OFF_R: usize = 0;
const SPEND_WIT_OFF_T: usize = SPEND_WIT_OFF_R + R_BYTES;
const SPEND_WIT_OFF_X: usize = SPEND_WIT_OFF_T + CREDIT_BYTES;
const SPEND_WIT_OFF_C: usize = SPEND_WIT_OFF_X + CREDIT_BYTES;
const SPEND_WIT_OFF_NF_NEXT: usize = SPEND_WIT_OFF_C + COMMITMENT_BYTES;
const SPEND_WIT_OFF_T_NEXT: usize = SPEND_WIT_OFF_NF_NEXT + NF_BYTES;
const SPEND_WIT_OFF_R_NEXT: usize = SPEND_WIT_OFF_T_NEXT + CREDIT_BYTES;
const SPEND_WIT_OFF_S: usize = SPEND_WIT_OFF_R_NEXT + R_BYTES;
const SPEND_WIT_OFF_K1: usize = SPEND_WIT_OFF_S + uov::N;
const SPEND_WIT_OFF_K2: usize = SPEND_WIT_OFF_K1 + CREDIT_BYTES;
const SPEND_WIT_OFF_COM_STATES: usize = SPEND_WIT_OFF_K2 + CREDIT_BYTES;
const SPEND_WIT_OFF_TAG_STATES: usize = SPEND_WIT_OFF_COM_STATES + COMMITTED_STATES_BYTES;
const SPEND_WIT_OFF_COM_NEXT_STATES: usize = SPEND_WIT_OFF_TAG_STATES + COMMITTED_STATES_BYTES;
const SPEND_WITNESS_BYTES: usize = SPEND_WIT_OFF_COM_NEXT_STATES + COMMITTED_STATES_BYTES; // 847
const SPEND_WITNESS_BITS: usize = 8 * SPEND_WITNESS_BYTES;
const SPEND_QS_DEGREE: usize = KECCAK_QS_DEGREE; // 9

const SPEND_COM_TO_WIT: InputMap = {
    let mut map = [-1i32; KP800_STATE_BYTES];
    let mut i = 0;
    while i < R_BYTES {
        map[COM_OFF_R + i] = (SPEND_WIT_OFF_R + i) as i32;
        i += 1;
    }
    let mut i = 0;
    while i < CREDIT_BYTES {
        map[COM_OFF_T + i] = (SPEND_WIT_OFF_T + i) as i32;
        i += 1;
    }
    map
};

const SPEND_TAG_TO_WIT: InputMap = {
    let mut map = [-1i32; KP800_STATE_BYTES];
    let mut i = 0;
    while i < COMMITMENT_BYTES {
        map[TAG_OFF_C + i] = (SPEND_WIT_OFF_C + i) as i32;
        i += 1;
    }
    let mut i = 0;
    while i < CREDIT_BYTES {
        map[TAG_OFF_X + i] = (SPEND_WIT_OFF_X + i) as i32;
        i += 1;
    }
    map
};

const SPEND_COM_NEXT_TO_WIT: InputMap = {
    let mut map = [-1i32; KP800_STATE_BYTES];
    let mut i = 0;
    while i < NF_BYTES {
        map[COM_OFF_NF + i] = (SPEND_WIT_OFF_NF_NEXT + i) as i32;
        i += 1;
    }
    let mut i = 0;
    while i < CREDIT_BYTES {
        map[COM_OFF_T + i] = (SPEND_WIT_OFF_T_NEXT + i) as i32;
        i += 1;
    }
    let mut i = 0;
    while i < R_BYTES {
        map[COM_OFF_R + i] = (SPEND_WIT_OFF_R_NEXT + i) as i32;
        i += 1;
    }
    map
};

const fn carries(a: u64, b: u64) -> u64 {
    let mut k = 0u64;
    let mut out = 0u64;
    let mut i = 0;
    while i < CREDIT_BITS {
        let ai = (a >> i) & 1;
        let bi = (b >> i) & 1;
        k = (ai & bi) | (ai & k) | (bi & k);
        out |= k << i;
        i += 1;
    }
    out
}

fn qs_add_credits<Q: QsBackend, FA, FB>(
    qs: &mut Q,
    a: FA,
    b: FB,
    wit_off_carries: usize,
) -> [Q::Bit<1>; CREDIT_BITS + 1]
where
    FA: Fn(&Q, usize) -> Q::Bit<1>,
    FB: Fn(&Q, usize) -> Q::Bit<1>,
{
    let zero = qs.const_bit::<1>(0);
    let mut sum = [zero; CREDIT_BITS + 1];
    let mut k = zero;
    for i in 0..CREDIT_BITS {
        let a_i = a(qs, i);
        let b_i = b(qs, i);
        sum[i] = qs.bit_add(qs.bit_add(a_i, b_i), k);
        let next = qs.get_witness_bit(8 * wit_off_carries + i);
        let ab = qs.mul_bit_bit::<1, 1, 2>(a_i, b_i);
        let ak = qs.mul_bit_bit::<1, 1, 2>(a_i, k);
        let bk = qs.mul_bit_bit::<1, 1, 2>(b_i, k);
        let maj = qs.bit_add(qs.bit_add(ab, ak), bk);
        let diff = qs.bit_add(maj, qs.bit_lift::<1, 2>(next));
        let v = qs.bit_to_val(diff);
        qs.add_constraint(v);
        k = next;
    }
    sum[CREDIT_BITS] = k;
    sum
}

pub struct SpendState {
    pub nf: Nullifier,
    pub t: Credits,
    pub r: Opening,
    pub x: Credits,
    pub s: uov::Preimage,
    pub nf_next: Nullifier,
    pub t_next: Credits,
    pub r_next: Opening,
}

pub fn encode_spend_witness(
    st: &SpendState,
    d: Credits,
    ctx_iss: &Context,
) -> [u8; SPEND_WITNESS_BYTES] {
    let mut w = [0u8; SPEND_WITNESS_BYTES];
    let com_in = encode_com_state(&st.nf, ctx_iss, st.t, &st.r);
    let com_out = keccak_p800(com_in);
    let c: Commitment = com_out[0..COMMITMENT_BYTES].try_into().unwrap();

    w[SPEND_WIT_OFF_R..SPEND_WIT_OFF_R + R_BYTES].copy_from_slice(&st.r);
    w[SPEND_WIT_OFF_T..SPEND_WIT_OFF_T + CREDIT_BYTES].copy_from_slice(&st.t.to_le_bytes());
    w[SPEND_WIT_OFF_X..SPEND_WIT_OFF_X + CREDIT_BYTES].copy_from_slice(&st.x.to_le_bytes());
    w[SPEND_WIT_OFF_C..SPEND_WIT_OFF_C + COMMITMENT_BYTES].copy_from_slice(&c);
    w[SPEND_WIT_OFF_NF_NEXT..SPEND_WIT_OFF_NF_NEXT + NF_BYTES].copy_from_slice(&st.nf_next);
    w[SPEND_WIT_OFF_T_NEXT..SPEND_WIT_OFF_T_NEXT + CREDIT_BYTES]
        .copy_from_slice(&st.t_next.to_le_bytes());
    w[SPEND_WIT_OFF_R_NEXT..SPEND_WIT_OFF_R_NEXT + R_BYTES].copy_from_slice(&st.r_next);
    w[SPEND_WIT_OFF_S..SPEND_WIT_OFF_S + uov::N].copy_from_slice(&st.s);
    w[SPEND_WIT_OFF_K1..SPEND_WIT_OFF_K1 + CREDIT_BYTES]
        .copy_from_slice(&carries(st.t, st.x).to_le_bytes());
    w[SPEND_WIT_OFF_K2..SPEND_WIT_OFF_K2 + CREDIT_BYTES]
        .copy_from_slice(&carries(st.t_next, d).to_le_bytes());

    encode_committed_states(
        &mut w[SPEND_WIT_OFF_COM_STATES..SPEND_WIT_OFF_COM_STATES + COMMITTED_STATES_BYTES],
        com_in,
    );
    encode_committed_states(
        &mut w[SPEND_WIT_OFF_TAG_STATES..SPEND_WIT_OFF_TAG_STATES + COMMITTED_STATES_BYTES],
        encode_tag_state(&c, st.x),
    );
    encode_committed_states(
        &mut w[SPEND_WIT_OFF_COM_NEXT_STATES
            ..SPEND_WIT_OFF_COM_NEXT_STATES + COMMITTED_STATES_BYTES],
        encode_com_state(&st.nf_next, ctx_iss, st.t_next, &st.r_next),
    );
    w
}

struct SpendInstance<'a> {
    pk: &'a PublicKey,
    nf: Nullifier,
    d: Credits,
    c_next: Commitment,
    ctx_iss: Context,
    /// VOLEitH message the proof is bound to; empty for an unbound spend.
    msg: &'a [u8],
}

struct SpendRelation;

impl VoleithRelation for SpendRelation {
    type Instance<'a> = SpendInstance<'a>;

    const WITNESS_BYTES: usize = SPEND_WITNESS_BYTES;
    const WITNESS_PREFIX_BYTES: usize = SPEND_WITNESS_BYTES;
    const QS_DEGREE: usize = SPEND_QS_DEGREE;
    const REUSE_CRT_WITNESS: bool = true;
    const DST: Dst = ACT_SPEND_PROOF_DST;

    fn hash_instance(hasher: &mut Shake, x: &Self::Instance<'_>) {
        hasher.update(x.pk.digest());
        hasher.update(&x.nf);
        hasher.update(&x.d.to_le_bytes());
        hasher.update(&x.c_next);
        hasher.update(&x.ctx_iss);
        // VOLEitH message, absorbed after the fixed-size instance fields the way
        // VOLE-IHAT absorbs `challenge_digest`. Empty: the unbound transcript.
        hasher.update(x.msg);
    }

    fn constraints<Q: QsBackend>(
        qs: &mut Q,
        x: &Self::Instance<'_>,
        chal2: &[u8; QS_CHALLENGE_BYTES],
    ) {
        // Bit constraints
        for i in 0..SPEND_WITNESS_BITS {
            let b = qs.get_witness_bit(i);
            qs.add_bit_constraint(b);
        }

        // V3: t + x = t' + d
        let sum1 = qs_add_credits(
            qs,
            |q, i| q.get_witness_bit(8 * SPEND_WIT_OFF_T + i),
            |q, i| q.get_witness_bit(8 * SPEND_WIT_OFF_X + i),
            SPEND_WIT_OFF_K1,
        );
        let d_val = x.d;
        let sum2 = qs_add_credits(
            qs,
            |q, i| q.get_witness_bit(8 * SPEND_WIT_OFF_T_NEXT + i),
            |q, i| q.const_bit::<1>(((d_val >> i) & 1) as u8),
            SPEND_WIT_OFF_K2,
        );
        for i in 0..=CREDIT_BITS {
            let diff = qs.bit_add(sum1[i], sum2[i]);
            let v = qs.bit_to_val(diff);
            qs.add_constraint(v);
        }

        // V1: Com() -> c
        let com_pub = encode_com_state(&x.nf, &x.ctx_iss, 0, &[0u8; R_BYTES]);
        let com_s0 = qs_input(qs, &com_pub, &SPEND_COM_TO_WIT);
        let com_out = qs_keccak(qs, com_s0, SPEND_WIT_OFF_COM_STATES, 8 * COMMITMENT_BYTES);
        for i in 0..(8 * COMMITMENT_BYTES) {
            let c_i = qs.get_witness_bit(8 * SPEND_WIT_OFF_C + i);
            let diff = qs.bit_add(com_out[i], qs.bit_lift::<1, OUTPUT_DEGREE>(c_i));
            let v = qs.bit_to_val(diff);
            qs.add_constraint(v);
        }

        // V1: Tag(c, x) -> P(s)
        let tag_pub = encode_tag_state(&[0u8; COMMITMENT_BYTES], 0);
        let tag_s0 = qs_input(qs, &tag_pub, &SPEND_TAG_TO_WIT);
        let tag_out = qs_keccak(qs, tag_s0, SPEND_WIT_OFF_TAG_STATES, 8 * uov::M);

        let l = Combination::from_chal2(chal2, &ACT_SPEND_COMBINE_DST);
        let s: [Q::Val<1>; uov::N] =
            core::array::from_fn(|i| qs.load_witness_8_bits_and_combine(8 * (SPEND_WIT_OFF_S + i)));
        let lp = qs_eval_combined_public_map(qs, x.pk, &s, &l);
        let mut ly = qs.const_val::<OUTPUT_DEGREE>(Poly128::ZERO);
        for k in 0..uov::M {
            let byte_k = qs_byte(qs, &tag_out, k);
            ly = qs.val_add(ly, qs.val_scale(l.coeff(k), byte_k));
        }
        let lp_lifted = qs.val_lift::<2, OUTPUT_DEGREE>(lp);
        let diff = qs.val_add(ly, lp_lifted);
        qs.add_constraint(diff);

        // V2: Com(nf', ctx_iss, t', r') -> c'
        let com_next_pub = encode_com_state(&[0u8; NF_BYTES], &x.ctx_iss, 0, &[0u8; R_BYTES]);
        let com_next_s0 = qs_input(qs, &com_next_pub, &SPEND_COM_NEXT_TO_WIT);
        let com_next_out =
            qs_keccak(qs, com_next_s0, SPEND_WIT_OFF_COM_NEXT_STATES, 8 * COMMITMENT_BYTES);
        for i in 0..(8 * COMMITMENT_BYTES) {
            let pub_bit = (x.c_next[i / 8] >> (i % 8)) & 1;
            let diff = qs.bit_add_const(com_next_out[i], pub_bit);
            let v = qs.bit_to_val(diff);
            qs.add_constraint(v);
        }
    }
}

const _: () = assert!(SPEND_PROOF_BYTES == SpendRelation::LAYOUT.total_bytes);

// --- Request/Response Layouts & Seed Expansion ---

const REQ_OFF_NF: usize = 0;
const REQ_OFF_D: usize = REQ_OFF_NF + NF_BYTES;
const REQ_OFF_C_NEXT: usize = REQ_OFF_D + CREDIT_BYTES;
const REQ_OFF_PROOF: usize = REQ_OFF_C_NEXT + COMMITMENT_BYTES;

const _: () = assert!(REQ_OFF_PROOF + SPEND_PROOF_BYTES == SPEND_REQUEST_BYTES);

const RESP_OFF_X: usize = 0;
const RESP_OFF_S: usize = RESP_OFF_X + CREDIT_BYTES;

const _: () = assert!(RESP_OFF_S + uov::N == SPEND_RESPONSE_BYTES);

fn expand_seed(dst: &Dst, seed: &Seed) -> (Nullifier, Opening, ProveSeed) {
    let mut xof = Shake::new_128();
    xof.update(dst);
    xof.update(seed);
    let mut nf = [0u8; NF_BYTES];
    let mut r = [0u8; R_BYTES];
    let mut rho = [0u8; SECPAR_BYTES];
    xof.squeeze(&mut nf);
    xof.squeeze(&mut r);
    xof.squeeze(&mut rho);
    (nf, r, rho)
}

// --- Public API ---

pub struct PendingToken {
    nf: Nullifier,
    r: Opening,
    t_init: Credits,
    c: Commitment,
}

impl PendingToken {
    pub const BYTES: usize = NF_BYTES + R_BYTES + CREDIT_BYTES + COMMITMENT_BYTES;

    pub fn nf(&self) -> &Nullifier {
        &self.nf
    }

    pub fn r(&self) -> &Opening {
        &self.r
    }

    pub fn t_init(&self) -> Credits {
        self.t_init
    }

    pub fn to_bytes(&self) -> [u8; Self::BYTES] {
        let mut out = [0u8; Self::BYTES];
        let mut off = 0;
        out[off..off + NF_BYTES].copy_from_slice(&self.nf);
        off += NF_BYTES;
        out[off..off + R_BYTES].copy_from_slice(&self.r);
        off += R_BYTES;
        out[off..off + CREDIT_BYTES].copy_from_slice(&self.t_init.to_le_bytes());
        off += CREDIT_BYTES;
        out[off..off + COMMITMENT_BYTES].copy_from_slice(&self.c);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != Self::BYTES {
            return None;
        }
        let mut off = 0;
        let nf = bytes[off..off + NF_BYTES].try_into().ok()?;
        off += NF_BYTES;
        let r = bytes[off..off + R_BYTES].try_into().ok()?;
        off += R_BYTES;
        let t_init = Credits::from_le_bytes(bytes[off..off + CREDIT_BYTES].try_into().ok()?);
        off += CREDIT_BYTES;
        let c = bytes[off..off + COMMITMENT_BYTES].try_into().ok()?;
        Some(Self { nf, r, t_init, c })
    }

    pub fn finalize_issue(self, pk: &PublicKey, response: &IssueResponse) -> Option<Token> {
        if pk.eval(response) != tag(&self.c, 0) {
            return None;
        }
        Some(Token {
            nf: self.nf,
            t: self.t_init,
            r: self.r,
            x: 0,
            s: *response,
        })
    }
}

impl Drop for PendingToken {
    fn drop(&mut self) {
        self.nf.zeroize();
        self.r.zeroize();
        self.c.zeroize();
    }
}

pub struct PendingSpend {
    nf: Nullifier,
    t: Credits,
    r: Opening,
    c: Commitment,
}

impl PendingSpend {
    pub const BYTES: usize = NF_BYTES + CREDIT_BYTES + R_BYTES + COMMITMENT_BYTES;

    pub fn nf(&self) -> &Nullifier {
        &self.nf
    }

    pub fn t(&self) -> Credits {
        self.t
    }

    pub fn r(&self) -> &Opening {
        &self.r
    }

    pub fn to_bytes(&self) -> [u8; Self::BYTES] {
        let mut out = [0u8; Self::BYTES];
        let mut off = 0;
        out[off..off + NF_BYTES].copy_from_slice(&self.nf);
        off += NF_BYTES;
        out[off..off + CREDIT_BYTES].copy_from_slice(&self.t.to_le_bytes());
        off += CREDIT_BYTES;
        out[off..off + R_BYTES].copy_from_slice(&self.r);
        off += R_BYTES;
        out[off..off + COMMITMENT_BYTES].copy_from_slice(&self.c);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != Self::BYTES {
            return None;
        }
        let mut off = 0;
        let nf = bytes[off..off + NF_BYTES].try_into().ok()?;
        off += NF_BYTES;
        let t = Credits::from_le_bytes(bytes[off..off + CREDIT_BYTES].try_into().ok()?);
        off += CREDIT_BYTES;
        let r = bytes[off..off + R_BYTES].try_into().ok()?;
        off += R_BYTES;
        let c = bytes[off..off + COMMITMENT_BYTES].try_into().ok()?;
        Some(Self { nf, t, r, c })
    }

    pub fn finalize_spend(self, pk: &PublicKey, response: &SpendResponse) -> Option<Token> {
        let x_next = Credits::from_le_bytes(
            response[RESP_OFF_X..RESP_OFF_X + CREDIT_BYTES]
                .try_into()
                .unwrap(),
        );
        let s_next: uov::Preimage = response[RESP_OFF_S..RESP_OFF_S + uov::N]
            .try_into()
            .unwrap();
        if pk.eval(&s_next) != tag(&self.c, x_next) {
            return None;
        }
        Some(Token {
            nf: self.nf,
            t: self.t,
            r: self.r,
            x: x_next,
            s: s_next,
        })
    }
}

impl Drop for PendingSpend {
    fn drop(&mut self) {
        self.nf.zeroize();
        self.r.zeroize();
        self.c.zeroize();
    }
}

pub struct Token {
    nf: Nullifier,
    t: Credits,
    r: Opening,
    x: Credits,
    s: uov::Preimage,
}

impl Token {
    pub const BYTES: usize = NF_BYTES + CREDIT_BYTES + R_BYTES + CREDIT_BYTES + uov::N;

    pub fn credit(&self) -> Credits {
        self.t
    }

    pub fn refund(&self) -> Credits {
        self.x
    }

    pub fn balance(&self) -> Credits {
        self.t.saturating_add(self.x)
    }

    pub fn nf(&self) -> &Nullifier {
        &self.nf
    }

    pub fn r(&self) -> &Opening {
        &self.r
    }

    pub fn s(&self) -> &uov::Preimage {
        &self.s
    }

    pub fn verify(&self, pk: &PublicKey, ctx_iss: &Context) -> bool {
        pk.eval(&self.s) == tag(&commit(&self.nf, ctx_iss, self.t, &self.r), self.x)
    }

    pub fn to_bytes(&self) -> [u8; Self::BYTES] {
        let mut out = [0u8; Self::BYTES];
        let mut off = 0;
        out[off..off + NF_BYTES].copy_from_slice(&self.nf);
        off += NF_BYTES;
        out[off..off + CREDIT_BYTES].copy_from_slice(&self.t.to_le_bytes());
        off += CREDIT_BYTES;
        out[off..off + R_BYTES].copy_from_slice(&self.r);
        off += R_BYTES;
        out[off..off + CREDIT_BYTES].copy_from_slice(&self.x.to_le_bytes());
        off += CREDIT_BYTES;
        out[off..off + uov::N].copy_from_slice(&self.s);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != Self::BYTES {
            return None;
        }
        let mut off = 0;
        let nf = bytes[off..off + NF_BYTES].try_into().ok()?;
        off += NF_BYTES;
        let t = Credits::from_le_bytes(bytes[off..off + CREDIT_BYTES].try_into().ok()?);
        off += CREDIT_BYTES;
        let r = bytes[off..off + R_BYTES].try_into().ok()?;
        off += R_BYTES;
        let x = Credits::from_le_bytes(bytes[off..off + CREDIT_BYTES].try_into().ok()?);
        off += CREDIT_BYTES;
        let s = bytes[off..off + uov::N].try_into().ok()?;
        Some(Self { nf, t, r, x, s })
    }

    /// Spends `d` credits with a proof bound to `msg`, the VOLEitH message.
    /// The verifier must pass the same `msg` to [`verify_spend`]; an empty
    /// `msg` gives the unbound spend.
    pub fn spend_request(
        self,
        pk: &PublicKey,
        d: Credits,
        ctx_iss: &Context,
        msg: &[u8],
    ) -> Result<SpendRequestResult, &'static str> {
        let mut seed = [0u8; SEED_BYTES];
        getrandom::getrandom(&mut seed).expect("OS RNG failed");
        self.spend_request_with_seed(pk, d, ctx_iss, msg, &seed)
    }

    pub fn spend_request_with_seed(
        self,
        pk: &PublicKey,
        d: Credits,
        ctx_iss: &Context,
        msg: &[u8],
        seed: &Seed,
    ) -> Result<SpendRequestResult, &'static str> {
        if pk.eval(&self.s) != tag(&commit(&self.nf, ctx_iss, self.t, &self.r), self.x) {
            return Err("VOLE-ACT: token wasn't issued by this Issuer for this issuance context");
        }

        let (lo, overflow) = self.t.overflowing_add(self.x);
        if !overflow && d > lo {
            return Err("VOLE-ACT: insufficient balance");
        }
        if overflow && d <= lo {
            return Err("VOLE-ACT: change exceeds the largest credit value");
        }
        let t_next = lo.wrapping_sub(d);

        let (nf_next, r_next, rho) = expand_seed(&ACT_SPEND_SEED_DST, seed);
        let c_next = commit(&nf_next, ctx_iss, t_next, &r_next);

        let st = SpendState {
            nf: self.nf,
            t: self.t,
            r: self.r,
            x: self.x,
            s: self.s,
            nf_next,
            t_next,
            r_next,
        };
        let witness = encode_spend_witness(&st, d, ctx_iss);

        let mut req = Box::new([0u8; SPEND_REQUEST_BYTES]);
        req[REQ_OFF_NF..REQ_OFF_NF + NF_BYTES].copy_from_slice(&self.nf);
        req[REQ_OFF_D..REQ_OFF_D + CREDIT_BYTES].copy_from_slice(&d.to_le_bytes());
        req[REQ_OFF_C_NEXT..REQ_OFF_C_NEXT + COMMITMENT_BYTES].copy_from_slice(&c_next);
        let inst = SpendInstance {
            pk,
            nf: self.nf,
            d,
            c_next,
            ctx_iss: *ctx_iss,
            msg,
        };
        voleith_prove::<SpendRelation, SPEND_QS_DEGREE>(
            &mut req[REQ_OFF_PROOF..],
            &witness,
            &inst,
            &rho,
        );

        Ok(SpendRequestResult {
            pending_spend: PendingSpend {
                nf: nf_next,
                t: t_next,
                r: r_next,
                c: c_next,
            },
            request: req,
        })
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

pub struct SpendRequestResult {
    pub pending_spend: PendingSpend,
    pub request: Box<SpendRequest>,
}

pub struct SpendResponseResult {
    pub response: SpendResponse,
    pub nf: Nullifier,
    pub d: Credits,
}

pub fn issue_request_with_seed(
    t_init: Credits,
    ctx_iss: &Context,
    seed: &Seed,
) -> Result<IssueRequestResult, &'static str> {
    if t_init == 0 {
        return Err("VOLE-ACT: initial credit must be positive");
    }
    let (nf, r, rho) = expand_seed(&ACT_ISSUE_SEED_DST, seed);
    let c = commit(&nf, ctx_iss, t_init, &r);
    let witness = encode_issue_witness(&nf, ctx_iss, t_init, &r);

    let mut req = Box::new([0u8; ISSUE_REQUEST_BYTES]);
    req[0..COMMITMENT_BYTES].copy_from_slice(&c);
    let inst = IssueInstance {
        c,
        t_init,
        ctx_iss: *ctx_iss,
    };
    voleith_prove::<IssueRelation, ISSUE_QS_DEGREE>(
        &mut req[COMMITMENT_BYTES..],
        &witness,
        &inst,
        &rho,
    );

    Ok(IssueRequestResult {
        pending_token: PendingToken { nf, r, t_init, c },
        request: req,
    })
}

pub fn issue_request(t_init: Credits, ctx_iss: &Context) -> Result<IssueRequestResult, &'static str> {
    if t_init == 0 {
        return Err("VOLE-ACT: initial credit must be positive");
    }
    let mut seed = [0u8; SEED_BYTES];
    getrandom::getrandom(&mut seed).expect("OS RNG failed");
    issue_request_with_seed(t_init, ctx_iss, &seed)
}

pub fn issue_response(
    sk: &uov::SecretKey,
    request: &IssueRequest,
    t_init: Credits,
    ctx_iss: &Context,
) -> Result<Option<IssueResponse>, &'static str> {
    if t_init == 0 {
        return Err("VOLE-ACT: initial credit must be positive");
    }
    let c: Commitment = request[0..COMMITMENT_BYTES].try_into().unwrap();
    let inst = IssueInstance {
        c,
        t_init,
        ctx_iss: *ctx_iss,
    };
    if !voleith_verify::<IssueRelation, ISSUE_QS_DEGREE>(&request[COMMITMENT_BYTES..], &inst) {
        return Ok(None);
    }
    Ok(Some(sk.derive_preimage(&tag(&c, 0))))
}

pub struct VerifiedSpend {
    nf: Nullifier,
    d: Credits,
    c_next: Commitment,
}

impl VerifiedSpend {
    pub fn nf(&self) -> Nullifier {
        self.nf
    }

    pub fn amount(&self) -> Credits {
        self.d
    }
}

pub fn spend_request_nullifier(request: &SpendRequest) -> Nullifier {
    request[REQ_OFF_NF..REQ_OFF_NF + NF_BYTES]
        .try_into()
        .unwrap()
}

pub fn spend_request_amount(request: &SpendRequest) -> Credits {
    Credits::from_le_bytes(
        request[REQ_OFF_D..REQ_OFF_D + CREDIT_BYTES]
            .try_into()
            .unwrap(),
    )
}

/// Verifies a spend proof bound to `msg`, the VOLEitH message the prover used.
pub fn verify_spend(
    pk: &PublicKey,
    request: &SpendRequest,
    ctx_iss: &Context,
    msg: &[u8],
) -> Option<VerifiedSpend> {
    let nf = spend_request_nullifier(request);
    let d = spend_request_amount(request);
    let c_next: Commitment = request[REQ_OFF_C_NEXT..REQ_OFF_C_NEXT + COMMITMENT_BYTES]
        .try_into()
        .unwrap();

    let inst = SpendInstance {
        pk,
        nf,
        d,
        c_next,
        ctx_iss: *ctx_iss,
        msg,
    };
    if !voleith_verify::<SpendRelation, SPEND_QS_DEGREE>(&request[REQ_OFF_PROOF..], &inst) {
        return None;
    }

    Some(VerifiedSpend { nf, d, c_next })
}

pub fn issue_refund(
    sk: &uov::SecretKey,
    verified: VerifiedSpend,
    refund: Credits,
) -> SpendResponseResult {
    let mut response = [0u8; SPEND_RESPONSE_BYTES];
    response[RESP_OFF_X..RESP_OFF_X + CREDIT_BYTES].copy_from_slice(&refund.to_le_bytes());
    let s_next = sk.derive_preimage(&tag(&verified.c_next, refund));
    response[RESP_OFF_S..RESP_OFF_S + uov::N].copy_from_slice(&s_next);

    SpendResponseResult {
        response,
        nf: verified.nf,
        d: verified.d,
    }
}

pub fn spend_response(
    sk: &uov::SecretKey,
    request: &SpendRequest,
    ctx_iss: &Context,
    msg: &[u8],
    refund: Credits,
) -> Option<SpendResponseResult> {
    let verified = verify_spend(sk.expanded_public_key(), request, ctx_iss, msg)?;
    Some(issue_refund(sk, verified, refund))
}
