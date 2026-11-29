//! Block-level functions (GP v0.8.1 §5 and Appendix C), written in the subset of Rust that Aeneas
//! translates, and proved equal to jam-lean's definitions in `lean/Refines/JamBlock/`.
//!
//! - [`encode`]: the hashes a block commits to, $\mathcal{H}(\mathcal{E}(\mathbf{H}))$ and
//!   $\mathbf{H}_X$ (jam-lean `JAM.Header.hash`, `JAM.Extrinsic.hash`).
//!
//! Blake2b-256 is a parameter, taken through [`jam_hash::Blake2b256`].
//!
//! Style: no `unsafe`, plain `while` loops, no iterator chains, no `dyn`.

pub mod encode;

#[cfg(test)]
mod tests;
