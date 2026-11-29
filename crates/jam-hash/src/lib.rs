//! The hash functions of the Gray Paper v0.8.1 (§3.8), written in the subset of Rust that Aeneas
//! translates, and the traits through which the other crates take them as parameters.
//!
//! * [`Blake2b256`]: $\mathcal{H}$, Blake2b-256 (RFC 7693); implemented by [`Blake2b`], proved.
//! * [`Keccak256`]: $\mathcal{H}_K$, Keccak-256 (FIPS 202 permutation, Keccak padding); implemented by
//!   [`Keccak`], proved.
//! * [`sha512::sha512`]: SHA-512 (FIPS 180-4), proved; it satisfies `Bridge.Sha512Refines`, the
//!   hypothesis on `jam-crypto-field`'s `Sha512` trait, which moves here in a later change.
//!
//! Each implementation is proved equal to its jam-lean definition in `lean/Refines/JamHash/`; the
//! proof is the witness that discharges the trait's refinement hypothesis (`Bridge.HashRefines`,
//! `Bridge.KeccakRefines`).
//!
//! Style (`docs/binary-friendly.md`): no `unsafe`, no SIMD, plain `while` loops, explicit `u64`
//! wrapping arithmetic.

pub mod blake2b;
pub mod keccak;
pub mod sha512;

pub use blake2b::Blake2b;
pub use keccak::Keccak;

/// $\mathcal{H}$: Blake2b-256, taken as a parameter. The theorems of the crates that take it hold
/// for any implementation whose output equals jam-lean's `JAM.Blake2b.hash256`
/// (`Bridge.HashRefines`); [`Blake2b`] is one, by theorem.
pub trait Blake2b256 {
    /// $\mathcal{H}(m)$: the 32-octet Blake2b-256 digest of `m`.
    fn hash256(m: &[u8]) -> [u8; 32];
}

/// $\mathcal{H}_K$: Keccak-256, taken as a parameter. The theorems hold for any implementation
/// whose output equals jam-lean's `JAM.Keccak.keccak256` (`Bridge.KeccakRefines`); [`Keccak`] is
/// one, by theorem.
pub trait Keccak256 {
    /// $\mathcal{H}_K(m)$: the 32-octet Keccak-256 digest of `m`.
    fn keccak256(m: &[u8]) -> [u8; 32];
}

