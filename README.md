# vole_in_rust

A pure-Rust implementation of [`cloudflareresearch/vole-mole`](https://github.com/cloudflareresearch/vole-mole): post-quantum anonymous credentials built from UOV (`ov-Ip-pkc`, GF(256), N=119, M=45) and the FAEST v3 VOLE-in-the-Head (VOLEitH) proof system.

> **Warning**: Experimental and unaudited. Do not use in production.

## Protocols Implemented

- **PomFRIT** (`vole_in_rust::pomfrit`): Blind signatures with delayed instance binding and partial witness binding (5,643-byte signatures).
- **VOLE-IHAT** (`vole_in_rust::ihat`): Issuer-Hiding Anonymous Tokens, both bound and unbound variants (up to 64 anchors).
- **VOLE-ACT** (`vole_in_rust::act`): Anonymous Credit Tokens with stateful balance conservation and refunds across multiple spends.
  Spend proofs are bound to a VOLEitH message `msg` (`spend_request`, `verify_spend`, `spend_response`): the verifier must pass the prover's `msg`, which is absorbed after the instance fields as VOLE-IHAT absorbs `challenge_digest`. An empty `msg` gives the unbound spend, the transcript the `act_kat.txt` vectors cover.
- **Primitives**:
  - `vole_in_rust::uov`: Pure-Rust UOV key generation, expansion, constant-time evaluation, deterministic preimage derivation, and QuickSilver circuit evaluation.
  - `vole_in_rust::keccak`: Keccak-p[800, 12] permutation and segmented degree-9 QuickSilver arithmetization.
  - Internal FAEST v3 VOLEitH engine (one-tree BAVC, CRT VOLECommit/Reconstruct, KOS VOLE check, QuickSilver prover/verifier, SHAKE128/256, GF(256)/GF(2^128)).

## Usage

```rust
use vole_in_rust::{pomfrit, uov};

let sk = uov::SecretKey::from_bytes(&uov::generate_secret_key_bytes());
let pk = uov::PublicKey::from_bytes(sk.public_key_bytes());
let msg = b"hello vole-in-rust";

let issue = pomfrit::issue_request(&pk, msg);
let resp = pomfrit::issue_response(&sk, &issue.request);
let sig = issue.pending.finalize_issue(&pk, &resp).expect("valid response");
assert!(pomfrit::verify(&pk, msg, &sig));
```

## Features

- `wasm_js` (off by default): randomness for JavaScript hosts on
  `wasm32-unknown-unknown`, through getrandom's `js` backend. Without it that
  target does not compile. Other targets ignore it.

## Testing

All Known Answer Tests (KATs) from `vole-mole` (`keccak_kat.txt`, `ihat_kat.txt`, `unbound_ihat_kat.txt`, `act_kat.txt`) are verified bit-for-bit:

```sh
cargo test --release
```

## License

BSD-3-Clause
