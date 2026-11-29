//! The prime fields of the Bandersnatch and Ring VRF crypto (GP v0.8.1 Appendix G), written in the
//! subset of Rust that Aeneas translates and proved equal to jam-lean's modular arithmetic
//! (`JamCrypto.Modular`, `JamCrypto.Field`) in `lean/Refines/JamCryptoField.lean`.
//!
//! * [`fr`]: 𝔽_r of BLS12-381 = the base field of Bandersnatch (255 bits, 4 limbs);
//! * [`fq`]: 𝔽_q of BLS12-381 (381 bits, 6 limbs).
//!
//! Montgomery form on 64-bit limbs, products in `u128` ([`limbs`]); generic over the limb count
//! ([`mont`]). Style: no `unsafe`, plain `while` loops, no iterator chains, no `dyn`.
//!
//! It also declares the [`Sha512`] trait shared by the crates that hash with SHA-512.

pub mod fq;
pub mod fr;
pub mod limbs;
pub mod mont;

/// SHA-512 (FIPS 180-4), taken as a parameter by the crates built on this one (the Bandersnatch
/// VRFs, Ed25519). The theorems hold for any implementation whose output equals jam-lean's
/// `JAM.Sha512.hash` (`Bridge.Sha512Refines`).
pub trait Sha512 {
    /// The 64-octet SHA-512 digest of `m`.
    fn sha512(m: &[u8]) -> [u8; 64];
}
