//! Pure-Rust implementation of `cloudflareresearch/vole-mole`:
//! post-quantum anonymous credentials based on UOV and FAEST v3 VOLE-in-the-Head (VOLEitH).
//!
//! Includes:
//! - [`keccak`]: Keccak-p[800, 12] permutation and QuickSilver circuit
//! - [`uov`]: UOV signature/preimage primitive (N=119, M=45 over GF(256))
//! - [`pomfrit`]: PomFRIT blind signatures
//! - [`ihat`]: VOLE-IHAT (bound and unbound) issuer-hiding anonymous tokens
//! - [`act`]: VOLE-ACT anonymous credit tokens

pub mod act;
pub(crate) mod aes_prg;
pub(crate) mod crt_tables;
pub(crate) mod ct;
pub(crate) mod dst;
pub(crate) mod gf;
pub mod ihat;
pub mod keccak;
pub mod pomfrit;
pub(crate) mod shake;
pub mod uov;
pub(crate) mod voleith;
