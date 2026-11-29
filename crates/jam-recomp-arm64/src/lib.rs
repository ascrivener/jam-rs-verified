//! The ARM64 backend of the proved PVM recompiler (docs/recompiler-core.md), written in the subset
//! of Rust that Aeneas translates.
//!
//! `encode`: the emitted instruction subset `ArmInst` and its 32-bit encoding. Proved in
//! `lean/Refines/JamRecompArm64/Encode.lean` (the Rust equals the Lean spec word `encWord`) and in
//! `lean-isa/` (LNSym's decoder maps `encWord x` back to `lnsymOf x`).
//!
//! Style: no `unsafe`, no iterator chains, no standard-library calls beyond checked and wrapping
//! integer arithmetic.

pub mod encode;

#[cfg(test)]
mod tests;
