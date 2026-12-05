//! VOLE-ACT spend proofs bound to a VOLEitH message, the way VOLE-IHAT binds
//! `challenge_digest`. The message is absorbed into the instance hash after
//! the instance fields; an empty message gives the transcript of the
//! unbound spend, so the checked-in KATs stay valid for it.

use vole_in_rust::{act, uov};

const CTX: act::Context = [7u8; act::CTX_BYTES];
const MSG: [u8; 32] = [0xA5; 32];

fn issuer() -> uov::SecretKey {
    uov::SecretKey::from_bytes(&[3u8; uov::SECRET_KEY_BYTES])
}

fn token(sk: &uov::SecretKey) -> act::Token {
    let iss = act::issue_request_with_seed(10, &CTX, &[1u8; act::SEED_BYTES]).unwrap();
    let resp = act::issue_response(sk, &iss.request, 10, &CTX)
        .unwrap()
        .expect("valid issue request");
    iss.pending_token
        .finalize_issue(sk.expanded_public_key(), &resp)
        .expect("valid issue response")
}

fn spend(sk: &uov::SecretKey, msg: &[u8]) -> Box<act::SpendRequest> {
    token(sk)
        .spend_request_with_seed(
            sk.expanded_public_key(),
            3,
            &CTX,
            msg,
            &[2u8; act::SEED_BYTES],
        )
        .unwrap()
        .request
}

#[test]
fn spend_verifies_under_its_message() {
    let sk = issuer();
    let req = spend(&sk, &MSG);
    assert!(act::verify_spend(sk.expanded_public_key(), &req, &CTX, &MSG).is_some());
    assert!(act::spend_response(&sk, &req, &CTX, &MSG, 1).is_some());
}

#[test]
fn spend_does_not_verify_under_another_message() {
    let sk = issuer();
    let req = spend(&sk, &MSG);
    let mut other = MSG;
    other[31] ^= 1;
    assert!(act::verify_spend(sk.expanded_public_key(), &req, &CTX, &other).is_none());
    assert!(act::verify_spend(sk.expanded_public_key(), &req, &CTX, &MSG[..31]).is_none());
    assert!(act::verify_spend(sk.expanded_public_key(), &req, &CTX, b"").is_none());
    assert!(act::spend_response(&sk, &req, &CTX, &other, 1).is_none());
}

#[test]
fn unbound_spend_does_not_verify_under_a_message() {
    let sk = issuer();
    let req = spend(&sk, b"");
    assert!(act::verify_spend(sk.expanded_public_key(), &req, &CTX, b"").is_some());
    assert!(act::verify_spend(sk.expanded_public_key(), &req, &CTX, &MSG).is_none());
    assert!(act::spend_response(&sk, &req, &CTX, &MSG, 1).is_none());
}

#[test]
fn the_message_changes_the_proof_and_not_the_public_fields() {
    let sk = issuer();
    let bound = spend(&sk, &MSG);
    let unbound = spend(&sk, b"");
    assert_eq!(
        act::spend_request_nullifier(&bound),
        act::spend_request_nullifier(&unbound)
    );
    assert_eq!(act::spend_request_amount(&bound), 3);
    assert_ne!(bound.as_slice(), unbound.as_slice());
}
