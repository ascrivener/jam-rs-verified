//! The prime fields of the Bandersnatch and Ring VRF crypto (GP v0.8.1 Appendix G), written in the
//! subset of Rust that Aeneas translates and proved equal to jam-lean's modular arithmetic
//! (`JamCrypto.Modular`, `JamCrypto.Field`) in `lean/Refines/JamCryptoField.lean`.
//!
//! * [`fr`]: 𝔽_r of BLS12-381 = the base field of Bandersnatch (255 bits, 4 limbs);
//! * [`fq`]: 𝔽_q of BLS12-381 (381 bits, 6 limbs).
//!
//! Montgomery form on 64-bit limbs, products in `u128` ([`limbs`]); generic over the limb count
//! ([`mont`]). Style: no `unsafe`, plain `while` loops, no iterator chains, no `dyn`.

pub mod fq;
pub mod fr;
pub mod limbs;
pub mod mont;
