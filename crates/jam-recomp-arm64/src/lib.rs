//! The PVM-to-ARM64 recompiler (docs/recompiler-core.md), written in the subset of Rust that
//! Aeneas translates, like `jam-pvm`. Its Lean translation is proved to lay out code as the
//! recompiler core's `LayoutSpec` requires (`lean/Refines/JamRecompArm64/`).
//!
//! Modules and owners (each owner edits only their own file):
//! - `module`, `compile`, `templates/mod.rs` (the dispatcher): the compiler (piece 5).
//! - `encode`: the ARM64 encoder (piece 3); its tests are in `tests` (`llvm_mc_agrees` cross-checks
//!   every family against LLVM's assembler).
//! - `templates::{alu, mem, control, misc}`: the template groups 2a–2d (piece 2).
//!
//! Style as in `jam-pvm`: no `unsafe`, plain `while` loops, no iterator chains.

pub mod compile;
pub mod encode;
pub mod module;
pub mod templates;

#[cfg(test)]
mod tests;
