//! Bit-for-bit Known Answer Tests (KATs) against `cloudflareresearch/vole-mole`
//! for Keccak-p[800, 12], VOLE-IHAT (bound & unbound), VOLE-ACT, plus end-to-end PomFRIT tests.

use std::fs;
use vole_in_rust::{act, ihat, keccak, pomfrit, uov};

fn from_hex(s: &str) -> Vec<u8> {
    assert_eq!(s.len() % 2, 0);
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

fn to_hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{:02x}", b)).collect()
}

fn from_hex_arr<const N: usize>(s: &str) -> [u8; N] {
    from_hex(s).try_into().unwrap()
}

#[test]
fn test_keccak_p800_kats() {
    let text = fs::read_to_string("tests/data/keccak_kat.txt").unwrap();
    let mut input: Option<keccak::Kp800State> = None;
    let mut count = 0;

    for line in text.lines() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let (k, v) = line.split_once(' ').unwrap();
        match k {
            "input" => input = Some(from_hex_arr(v)),
            "output" => {
                let inp = input.take().unwrap();
                let expected: keccak::Kp800State = from_hex_arr(v);
                assert_eq!(keccak::keccak_p800(inp), expected);
                count += 1;
            }
            _ => panic!("unexpected key {k}"),
        }
    }
    assert!(count >= 2);
}

#[test]
fn test_ihat_kats() {
    let text = fs::read_to_string("tests/data/ihat_kat.txt").unwrap();
    let mut blocks: Vec<Vec<(String, String)>> = Vec::new();
    let mut cur = Vec::new();
    for line in text.lines() {
        let line = line.trim();
        if line.starts_with('#') {
            continue;
        }
        if line.is_empty() {
            if !cur.is_empty() {
                blocks.push(std::mem::take(&mut cur));
            }
            continue;
        }
        let (k, v) = line.split_once(' ').unwrap();
        cur.push((k.to_string(), v.to_string()));
    }
    if !cur.is_empty() {
        blocks.push(cur);
    }
    assert!(!blocks.is_empty());

    for (idx, block) in blocks.iter().enumerate() {
        let get = |name: &str| -> &str {
            &block.iter().find(|(k, _)| k == name).unwrap().1
        };
        let issue_seed: ihat::Seed = from_hex_arr(get("issue_seed"));
        let redeem_seed: ihat::Seed = from_hex_arr(get("redeem_seed"));
        let ctx_iss: ihat::Context = from_hex_arr(get("ctx_iss"));
        let ctx_red: ihat::Context = from_hex_arr(get("ctx_red"));
        let challenge_digest: ihat::ChallengeDigest = from_hex_arr(get("challenge_digest"));
        let anchor_count: usize = get("anchor_count").parse().unwrap();
        let issuer: usize = get("issuer").parse().unwrap();
        let anchor_sks: Vec<uov::SecretKey> = block
            .iter()
            .filter(|(k, _)| k == "anchor_sk")
            .map(|(_, v)| uov::SecretKey::from_bytes(&from_hex_arr(v)))
            .collect();
        assert_eq!(anchor_sks.len(), anchor_count);

        let expected_nf: ihat::Nullifier = from_hex_arr(get("nf"));
        let expected_r: ihat::Opening = from_hex_arr(get("r"));
        let expected_commitment: ihat::Commitment = from_hex_arr(get("commitment"));
        let expected_issue_witness = from_hex(get("issue_witness"));
        let expected_issue_request = from_hex(get("issue_request"));
        let expected_issue_response: ihat::IssueResponse = from_hex_arr(get("issue_response"));
        let expected_redeem_witness = from_hex(get("redeem_witness"));
        let expected_redeem_request = from_hex(get("redeem_request"));
        let expected_redeemed_nf: ihat::Nullifier = from_hex_arr(get("redeemed_nf"));

        // 1. Issue request
        let iss = ihat::issue_request_with_seed(&ctx_iss, &ctx_red, &issue_seed);
        assert_eq!(*iss.pending_token.nf(), expected_nf, "vec {idx} nf");
        assert_eq!(*iss.pending_token.r(), expected_r, "vec {idx} r");
        assert_eq!(
            ihat::commit(&expected_nf, &ctx_iss, &ctx_red, &expected_r),
            expected_commitment,
            "vec {idx} commitment"
        );
        assert_eq!(
            ihat::encode_issue_witness(&expected_nf, &ctx_iss, &ctx_red, &expected_r).as_slice(),
            expected_issue_witness.as_slice(),
            "vec {idx} issue_witness"
        );
        assert_eq!(
            to_hex(iss.request.as_slice()),
            to_hex(&expected_issue_request),
            "vec {idx} issue_request"
        );

        // 2. Issue response
        let resp = ihat::issue_response(&anchor_sks[issuer], &iss.request, &ctx_iss)
            .expect("issue_response failed");
        assert_eq!(resp, expected_issue_response, "vec {idx} issue_response");

        // 3. Finalize issue
        let token = iss
            .pending_token
            .finalize_issue(anchor_sks[issuer].expanded_public_key(), &resp)
            .expect("finalize_issue failed");

        // 4. Redeem request
        let pk_refs: Vec<&uov::PublicKey> = anchor_sks
            .iter()
            .map(|sk| sk.expanded_public_key())
            .collect();
        let anchors = ihat::AnchorSet::new(pk_refs).unwrap();

        assert_eq!(
            ihat::encode_redeem_witness(&expected_nf, &ctx_iss, &ctx_red, &expected_r, &resp, issuer)
                .as_slice(),
            expected_redeem_witness.as_slice(),
            "vec {idx} redeem_witness"
        );

        let redeem_req = token
            .redeem_request_with_seed(&anchors, &ctx_iss, &ctx_red, &challenge_digest, &redeem_seed)
            .expect("redeem_request failed");
        assert_eq!(
            to_hex(redeem_req.as_slice()),
            to_hex(&expected_redeem_request),
            "vec {idx} redeem_request"
        );

        // 5. Finalize redeem
        let nf_out = ihat::finalize_redeem(
            &anchors,
            &redeem_req,
            &ctx_iss,
            &ctx_red,
            &challenge_digest,
        )
        .expect("finalize_redeem failed");
        assert_eq!(nf_out, expected_redeemed_nf, "vec {idx} redeemed_nf");
    }
}

#[test]
fn test_unbound_ihat_kats() {
    let text = fs::read_to_string("tests/data/unbound_ihat_kat.txt").unwrap();
    let mut lines: Vec<(String, String)> = Vec::new();
    for line in text.lines() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let (k, v) = line.split_once(' ').unwrap();
        lines.push((k.to_string(), v.to_string()));
    }

    let mut pos = 0usize;
    let mut vec_idx = 0usize;
    while pos < lines.len() {
        let mut next = |expected_key: &str| -> String {
            let (ref k, ref v) = lines[pos];
            assert_eq!(k, expected_key, "at line {pos}");
            pos += 1;
            v.clone()
        };

        let issue_seed: ihat::Seed = from_hex_arr(&next("issue_seed"));
        let ctx_iss: ihat::Context = from_hex_arr(&next("ctx_iss"));
        let anchor_count: usize = next("anchor_count").parse().unwrap();
        let issuer: usize = next("issuer").parse().unwrap();
        let mut anchor_sks = Vec::with_capacity(anchor_count);
        for _ in 0..anchor_count {
            anchor_sks.push(uov::SecretKey::from_bytes(&from_hex_arr(&next("anchor_sk"))));
        }

        let expected_nf_key: ihat::NfKey = from_hex_arr(&next("nf_key"));
        let expected_r: ihat::Opening = from_hex_arr(&next("r"));
        let expected_commitment: ihat::Commitment = from_hex_arr(&next("commitment"));
        let expected_issue_witness = from_hex(&next("issue_witness"));
        let expected_issue_request = from_hex(&next("issue_request"));
        let expected_issue_response: ihat::IssueResponse = from_hex_arr(&next("issue_response"));
        let redemption_count: usize = next("redemption_count").parse().unwrap();

        let iss = ihat::unbound_issue_request_with_seed(&ctx_iss, &issue_seed);
        assert_eq!(*iss.pending_token.nf_key(), expected_nf_key, "vec {vec_idx} nf_key");
        assert_eq!(*iss.pending_token.r(), expected_r, "vec {vec_idx} r");
        assert_eq!(
            ihat::unbound_commit(&expected_nf_key, &ctx_iss, &expected_r),
            expected_commitment,
            "vec {vec_idx} commitment"
        );
        assert_eq!(
            ihat::encode_unbound_issue_witness(&expected_nf_key, &ctx_iss, &expected_r).as_slice(),
            expected_issue_witness.as_slice(),
            "vec {vec_idx} issue_witness"
        );
        assert_eq!(
            to_hex(iss.request.as_slice()),
            to_hex(&expected_issue_request),
            "vec {vec_idx} issue_request"
        );

        let resp = ihat::unbound_issue_response(&anchor_sks[issuer], &iss.request, &ctx_iss)
            .expect("unbound_issue_response failed");
        assert_eq!(resp, expected_issue_response, "vec {vec_idx} issue_response");

        let token = iss
            .pending_token
            .finalize_issue(anchor_sks[issuer].expanded_public_key(), &resp)
            .expect("finalize_issue failed");

        let pk_refs: Vec<&uov::PublicKey> = anchor_sks
            .iter()
            .map(|sk| sk.expanded_public_key())
            .collect();
        let anchors = ihat::AnchorSet::new(pk_refs).unwrap();

        for red_idx in 0..redemption_count {
            let redeem_seed: ihat::Seed = from_hex_arr(&next("redeem_seed"));
            let ctx_red: ihat::Context = from_hex_arr(&next("ctx_red"));
            let challenge_digest: ihat::ChallengeDigest = from_hex_arr(&next("challenge_digest"));
            let expected_nf: ihat::Nullifier = from_hex_arr(&next("nf"));
            let expected_redeem_witness = from_hex(&next("redeem_witness"));
            let expected_redeem_request = from_hex(&next("redeem_request"));

            assert_eq!(
                ihat::derive(&expected_nf_key, &ctx_red),
                expected_nf,
                "vec {vec_idx} red {red_idx} nf"
            );
            assert_eq!(
                ihat::encode_unbound_redeem_witness(
                    &expected_nf_key,
                    &ctx_iss,
                    &ctx_red,
                    &expected_r,
                    &resp,
                    issuer,
                )
                .as_slice(),
                expected_redeem_witness.as_slice(),
                "vec {vec_idx} red {red_idx} redeem_witness"
            );

            let redeem_req = token
                .redeem_request_with_seed(
                    &anchors,
                    &ctx_iss,
                    &ctx_red,
                    &challenge_digest,
                    &redeem_seed,
                )
                .expect("unbound_redeem_request failed");
            assert_eq!(
                to_hex(redeem_req.as_slice()),
                to_hex(&expected_redeem_request),
                "vec {vec_idx} red {red_idx} redeem_request"
            );

            let nf_out = ihat::unbound_finalize_redeem(
                &anchors,
                &redeem_req,
                &ctx_iss,
                &ctx_red,
                &challenge_digest,
            )
            .expect("unbound_finalize_redeem failed");
            assert_eq!(nf_out, expected_nf, "vec {vec_idx} red {red_idx} redeemed_nf");
        }

        vec_idx += 1;
    }
    assert!(vec_idx >= 1);
}

#[test]
fn test_act_kats() {
    let text = fs::read_to_string("tests/data/act_kat.txt").unwrap();
    let mut lines: Vec<(String, String)> = Vec::new();
    for line in text.lines() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let (k, v) = line.split_once(' ').unwrap();
        lines.push((k.to_string(), v.to_string()));
    }

    let mut pos = 0usize;
    let mut vec_idx = 0usize;
    while pos < lines.len() {
        let mut next = |expected_key: &str| -> String {
            let (ref k, ref v) = lines[pos];
            assert_eq!(k, expected_key, "at line {pos}");
            pos += 1;
            v.clone()
        };

        let issue_seed: act::Seed = from_hex_arr(&next("issue_seed"));
        let ctx_iss: act::Context = from_hex_arr(&next("ctx_iss"));
        let t_init: act::Credits = next("t_init").parse().unwrap();
        let issuer_sk = uov::SecretKey::from_bytes(&from_hex_arr(&next("issuer_sk")));
        let expected_nf: act::Nullifier = from_hex_arr(&next("nf"));
        let expected_r: act::Opening = from_hex_arr(&next("r"));
        let expected_commitment: act::Commitment = from_hex_arr(&next("commitment"));
        let expected_issue_witness = from_hex(&next("issue_witness"));
        let expected_issue_request = from_hex(&next("issue_request"));
        let expected_issue_response: act::IssueResponse = from_hex_arr(&next("issue_response"));
        let spend_count: usize = next("spend_count").parse().unwrap();

        let iss = act::issue_request_with_seed(t_init, &ctx_iss, &issue_seed).unwrap();
        assert_eq!(*iss.pending_token.nf(), expected_nf, "vec {vec_idx} nf");
        assert_eq!(*iss.pending_token.r(), expected_r, "vec {vec_idx} r");
        assert_eq!(
            act::commit(&expected_nf, &ctx_iss, t_init, &expected_r),
            expected_commitment
        );
        assert_eq!(
            act::encode_issue_witness(&expected_nf, &ctx_iss, t_init, &expected_r).as_slice(),
            expected_issue_witness.as_slice()
        );
        assert_eq!(
            to_hex(iss.request.as_slice()),
            to_hex(&expected_issue_request),
            "vec {vec_idx} issue_request"
        );

        let resp = act::issue_response(&issuer_sk, &iss.request, t_init, &ctx_iss)
            .unwrap()
            .expect("issue_response failed");
        assert_eq!(resp, expected_issue_response);

        let mut token = iss
            .pending_token
            .finalize_issue(issuer_sk.expanded_public_key(), &resp)
            .expect("finalize_issue failed");

        for spend_idx in 0..spend_count {
            let spend_seed: act::Seed = from_hex_arr(&next("spend_seed"));
            let d: act::Credits = next("d").parse().unwrap();
            let refund: act::Credits = next("refund").parse().unwrap();
            let expected_nf_next: act::Nullifier = from_hex_arr(&next("nf_next"));
            let expected_t_next: act::Credits = next("t_next").parse().unwrap();
            let expected_r_next: act::Opening = from_hex_arr(&next("r_next"));
            let expected_spend_witness = from_hex(&next("spend_witness"));
            let expected_spend_request = from_hex(&next("spend_request"));
            let expected_spend_response: act::SpendResponse = from_hex_arr(&next("spend_response"));
            let expected_spent_nf = *token.nf();

            let st = act::SpendState {
                nf: *token.nf(),
                t: token.credit(),
                r: *token.r(),
                x: token.refund(),
                s: *token.s(),
                nf_next: expected_nf_next,
                t_next: expected_t_next,
                r_next: expected_r_next,
            };
            assert_eq!(
                act::encode_spend_witness(&st, d, &ctx_iss).as_slice(),
                expected_spend_witness.as_slice(),
                "vec {vec_idx} spend {spend_idx} spend_witness"
            );

            let spend_res = token
                .spend_request_with_seed(
                    issuer_sk.expanded_public_key(),
                    d,
                    &ctx_iss,
                    b"",
                    &spend_seed,
                )
                .expect("spend_request failed");
            assert_eq!(*spend_res.pending_spend.nf(), expected_nf_next);
            assert_eq!(spend_res.pending_spend.t(), expected_t_next);
            assert_eq!(*spend_res.pending_spend.r(), expected_r_next);
            assert_eq!(
                to_hex(spend_res.request.as_slice()),
                to_hex(&expected_spend_request),
                "vec {vec_idx} spend {spend_idx} spend_request"
            );

            let resp_res =
                act::spend_response(&issuer_sk, &spend_res.request, &ctx_iss, b"", refund)
                    .expect("spend_response failed");
            assert_eq!(resp_res.nf, expected_spent_nf);
            assert_eq!(resp_res.d, d);
            assert_eq!(resp_res.response, expected_spend_response);

            token = spend_res
                .pending_spend
                .finalize_spend(issuer_sk.expanded_public_key(), &resp_res.response)
                .expect("finalize_spend failed");
            assert_eq!(token.credit(), expected_t_next);
            assert_eq!(token.refund(), refund);
        }

        vec_idx += 1;
    }
    assert!(vec_idx >= 1);
}

#[test]
fn test_pomfrit_end_to_end() {
    let sk_bytes = [0x42u8; uov::SECRET_KEY_BYTES];
    let sk = uov::SecretKey::from_bytes(&sk_bytes);
    let pk = uov::PublicKey::from_bytes(sk.public_key_bytes());
    let msg = b"Hello, PomFRIT in Rust!";

    let seed = [0x11u8; pomfrit::SEED_BYTES];
    let res = pomfrit::issue_request_with_seed(&pk, msg, &seed);
    let resp = pomfrit::issue_response(&sk, &res.request);
    let sig = res
        .pending
        .finalize_issue(&pk, &resp)
        .expect("finalize_issue failed");

    assert!(pomfrit::verify(&pk, msg, &sig));
    // Wrong message fails
    assert!(!pomfrit::verify(&pk, b"wrong message", &sig));
    // Tampered signature fails
    let mut bad_sig = sig;
    bad_sig[0] ^= 1;
    assert!(!pomfrit::verify(&pk, msg, &bad_sig));
    let mut bad_sig2 = sig;
    bad_sig2[pomfrit::SIGNATURE_BYTES - 1] ^= 1;
    assert!(!pomfrit::verify(&pk, msg, &bad_sig2));
}
