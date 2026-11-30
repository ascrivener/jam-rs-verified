//! The hash functions of the Gray Paper v0.8.1 (§3.8), written in the subset of Rust that Aeneas
//! translates, and the traits through which the other crates take them as parameters.
//!
//! * [`Blake2b256`]: $\mathcal{H}$, Blake2b-256 (RFC 7693); implemented by [`Blake2b`], proved.
//! * [`Keccak256`]: $\mathcal{H}_K$, Keccak-256 (FIPS 202 permutation, Keccak padding); implemented by
//!   [`Keccak`], proved.
//! * [`Shake128`]: SHAKE128 (FIPS 202), used by the ring proof's transcript; implemented by
//!   [`Shake`], proved.
//!
//! SHA-512's trait moves here from `jam-crypto-field`, with its proved implementation, in a later
//! change.
//!
//! Each implementation is proved equal to its jam-lean definition in `lean/Refines/JamHash/`; the
//! proof is the witness that discharges the trait's refinement hypothesis (`Bridge.HashRefines`,
//! `Bridge.KeccakRefines`).
//!
//! Style (`docs/binary-friendly.md`): no `unsafe`, no SIMD, plain `while` loops, explicit `u64`
//! wrapping arithmetic.

pub mod blake2b;
pub mod keccak;
pub mod shake;

pub use blake2b::Blake2b;
pub use keccak::Keccak;
pub use shake::Shake;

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


/// SHAKE128 (FIPS 202), taken as a parameter by the ring-proof verifier. The theorems hold for any
/// implementation whose output equals jam-lean's `JamCrypto.Ring.shake128` (`Bridge.Shake128Refines`);
/// [`Shake`] is one, by theorem.
pub trait Shake128 {
    /// The first `n` octets of SHAKE128 of `m`.
    fn shake128(m: &[u8], n: usize) -> Vec<u8>;
}
