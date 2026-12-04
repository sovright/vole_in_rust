//! Domain separation tags (DSTs) for all protocols.
//!
//! A DST is 7 bytes: a 4-byte protocol identifier, the protocol version, a purpose, and an index.

pub const DST_BYTES: usize = 7;
pub type Dst = [u8; DST_BYTES];

pub const POMFRIT_VERSION: u8 = 0;
pub const IHAT_VERSION: u8 = 0;
pub const UNBOUND_IHAT_VERSION: u8 = 1;
pub const ACT_VERSION: u8 = 0;

pub const fn make_dst(protocol: &[u8; 4], version: u8, purpose: u8, index: u8) -> Dst {
    [
        protocol[0],
        protocol[1],
        protocol[2],
        protocol[3],
        version,
        purpose,
        index,
    ]
}

// VOLE-ACT
pub const ACT_COM_DST: Dst = make_dst(b"rata", ACT_VERSION, b'c', b'0');
pub const ACT_ISSUE_PROOF_DST: Dst = make_dst(b"rata", ACT_VERSION, b'i', b'0');
pub const ACT_ISSUE_SEED_DST: Dst = make_dst(b"rata", ACT_VERSION, b's', b'0');
pub const ACT_SPEND_COMBINE_DST: Dst = make_dst(b"rata", ACT_VERSION, b'l', b'0');
pub const ACT_SPEND_PROOF_DST: Dst = make_dst(b"rata", ACT_VERSION, b'p', b'0');
pub const ACT_SPEND_SEED_DST: Dst = make_dst(b"rata", ACT_VERSION, b's', b'1');
pub const ACT_TAG_DST: Dst = make_dst(b"rata", ACT_VERSION, b't', b'0');

// VOLE-IHAT
pub const IHAT_COM_DST: Dst = make_dst(b"mous", IHAT_VERSION, b'c', b'0');
pub const IHAT_ISSUE_PROOF_DST: Dst = make_dst(b"mous", IHAT_VERSION, b'i', b'0');
pub const IHAT_ISSUE_SEED_DST: Dst = make_dst(b"mous", IHAT_VERSION, b's', b'0');
pub const IHAT_REDEEM_COMBINE_DST: Dst = make_dst(b"mous", IHAT_VERSION, b'l', b'0');
pub const IHAT_REDEEM_PROOF_DST: Dst = make_dst(b"mous", IHAT_VERSION, b'r', b'0');
pub const IHAT_REDEEM_SEED_DST: Dst = make_dst(b"mous", IHAT_VERSION, b's', b'1');

// VOLE-IHAT (unbound tokens)
pub const UNBOUND_IHAT_COM_DST: Dst = make_dst(b"mous", UNBOUND_IHAT_VERSION, b'c', b'0');
pub const UNBOUND_IHAT_DERIVE_DST: Dst = make_dst(b"mous", UNBOUND_IHAT_VERSION, b'd', b'0');
pub const UNBOUND_IHAT_ISSUE_PROOF_DST: Dst = make_dst(b"mous", UNBOUND_IHAT_VERSION, b'i', b'0');
pub const UNBOUND_IHAT_ISSUE_SEED_DST: Dst = make_dst(b"mous", UNBOUND_IHAT_VERSION, b's', b'0');
pub const UNBOUND_IHAT_REDEEM_COMBINE_DST: Dst =
    make_dst(b"mous", UNBOUND_IHAT_VERSION, b'l', b'0');
pub const UNBOUND_IHAT_REDEEM_PROOF_DST: Dst =
    make_dst(b"mous", UNBOUND_IHAT_VERSION, b'r', b'0');
pub const UNBOUND_IHAT_REDEEM_SEED_DST: Dst =
    make_dst(b"mous", UNBOUND_IHAT_VERSION, b's', b'1');

// PomFRIT
pub const POMFRIT_COMBINE_DST: Dst = make_dst(b"pomf", POMFRIT_VERSION, b'l', b'0');
pub const POMFRIT_PROOF_DST: Dst = make_dst(b"pomf", POMFRIT_VERSION, b'p', b'0');
pub const POMFRIT_REFRESHER_DST: Dst = make_dst(b"pomf", POMFRIT_VERSION, b'r', b'0');
pub const POMFRIT_SEED_DST: Dst = make_dst(b"pomf", POMFRIT_VERSION, b's', b'0');
pub const POMFRIT_TARGET_DST: Dst = make_dst(b"pomf", POMFRIT_VERSION, b'h', b'0');

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dsts_are_distinct() {
        let all = [
            ACT_COM_DST,
            ACT_ISSUE_PROOF_DST,
            ACT_ISSUE_SEED_DST,
            ACT_SPEND_COMBINE_DST,
            ACT_SPEND_PROOF_DST,
            ACT_SPEND_SEED_DST,
            ACT_TAG_DST,
            IHAT_COM_DST,
            IHAT_ISSUE_PROOF_DST,
            IHAT_ISSUE_SEED_DST,
            IHAT_REDEEM_COMBINE_DST,
            IHAT_REDEEM_PROOF_DST,
            IHAT_REDEEM_SEED_DST,
            POMFRIT_COMBINE_DST,
            POMFRIT_PROOF_DST,
            POMFRIT_REFRESHER_DST,
            POMFRIT_SEED_DST,
            POMFRIT_TARGET_DST,
            UNBOUND_IHAT_COM_DST,
            UNBOUND_IHAT_DERIVE_DST,
            UNBOUND_IHAT_ISSUE_PROOF_DST,
            UNBOUND_IHAT_ISSUE_SEED_DST,
            UNBOUND_IHAT_REDEEM_COMBINE_DST,
            UNBOUND_IHAT_REDEEM_PROOF_DST,
            UNBOUND_IHAT_REDEEM_SEED_DST,
        ];
        for i in 0..all.len() {
            for j in (i + 1)..all.len() {
                assert_ne!(all[i], all[j]);
            }
        }
    }
}
