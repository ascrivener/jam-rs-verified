//! BLS12-381 for the ring VRF (GP v0.8.1 Appendix G), written in the subset of Rust that Aeneas
//! translates and proved equal to jam-lean's plain-Lean `JamCrypto.Pairing` in
//! `lean/Refines/JamBls12381.lean`.
//!
//! * [`fq2`], [`fq6`], [`fq12`]: the extension tower
//!   $\mathbb{F}_{q^2} = \mathbb{F}_q[u]/(u^2 + 1)$, $\mathbb{F}_{q^6} = \mathbb{F}_{q^2}[v]/(v^3 - \xi)$
//!   with $\xi = 1 + u$, $\mathbb{F}_{q^{12}} = \mathbb{F}_{q^6}[w]/(w^2 - v)$, with jam-lean's
//!   formulas operation for operation.
//!
//! The base field is `jam_crypto_field::fq` (Montgomery form); inversion is jam-lean's extended
//! Euclidean algorithm (`fq::inv_euclid`). Style: no `unsafe`, plain `while` loops, no iterator
//! chains, no `dyn`.

pub mod fq12;
pub mod fq2;
pub mod fq6;
pub mod g1;
pub mod pairing;
