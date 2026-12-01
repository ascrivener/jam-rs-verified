//! The ring root $\mathcal{O}$ of the Bandersnatch ring VRF (GP v0.8.1 Appendix G), written in the
//! subset of Rust that Aeneas translates and proved equal to jam-lean's `JamCrypto.Ring.root` in
//! `lean/Refines/JamRing.lean`.
//!
//! * [`field`]: what the ring needs of $\mathbb{F}_r$ beyond `jam_crypto_field::fr`: jam-lean's
//!   Tonelli–Shanks square root (`Fr.sqrt?`) step for step, and batch inversion (`Fr.batchInv`).
//! * [`curve`]: Bandersnatch in extended twisted Edwards coordinates (`Ring.Curve`): addition,
//!   doubling, the windowed scalar multiplication, the subgroup check and key decoding.
//! * [`ntt`]: the radix-2 NTT and interpolation over $\mathbb{F}_r$ (`Ring.ntt`, `Ring.interpolate`).
//! * [`srs`]: the KZG SRS file (`Ring.Srs.parse`).
//! * [`root`]: the ring's columns, their KZG commitments and the root (`Ring.root`).
//!
//! Style: no `unsafe`, plain `while` loops, no iterator chains, no closures, no `dyn`.

pub mod curve;
pub mod field;
pub mod ntt;
pub mod root;
pub mod srs;
pub mod verify;
