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
pub mod thin;
pub mod transcript;

/// SHA-512 (FIPS 180-4), taken as a parameter. The theorems hold for any implementation whose
/// output equals jam-lean's `JAM.Sha512.hash`.
pub trait Sha512 {
    /// The 64-octet SHA-512 digest of `m`.
    fn sha512(m: &[u8]) -> [u8; 64];
}
