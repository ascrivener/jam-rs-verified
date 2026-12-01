//! The Bandersnatch VRF primitives that JAM block import needs (GP v0.8.1 Appendix G), written in
//! the subset of Rust that Aeneas translates and proved equal to jam-lean's plain-Lean
//! `JamCrypto` in `lean/Refines/JamBandersnatch.lean`, on the path jam-lean's closed model
//! `JAM.crypto` fixes (GP v0.8.1, the VRF spec's Draft 35, `Reading.vectors`).
//!
//! * [`thin::verify`], [`thin::output`]: $\bar{\mathbb{V}}$ and $\mathcal{Y}$ (Thin VRF);
//! * [`edwards`], [`codec`], [`h2c`], [`transcript`]: the curve, encodings, hash to curve and
//!   transcript they are built from.
//!
//! SHA-512 is taken as a parameter ([`Sha512`]). Style: no `unsafe`, plain `while` loops, no
//! iterator chains, no `dyn`.

pub mod bytes;
pub mod codec;
pub mod edwards;
pub mod h2c;
pub mod pedersen;
pub mod thin;
pub mod transcript;

/// SHA-512, taken as a parameter (declared in `jam-crypto-field`, shared with Ed25519).
pub use jam_crypto_field::Sha512;
