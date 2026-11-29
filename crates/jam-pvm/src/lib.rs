//! The Polkadot Virtual Machine of the Gray Paper v0.8.1, Appendix A, written in the subset of Rust
//! that Aeneas translates. Each function is proved equal to its jam-lean definition (`PVM.*`) in
//! `lean/Refines/JamPvm/`.
//!
//! Style: no `unsafe`, plain `while` loops, no iterator chains, no standard-library calls beyond
//! slice indexing and checked integer arithmetic.
//!
//! Modules (each with its own Lean files `lean/{Spec,Bridge,Refines}/JamPvm/<Module>.lean`):
//! `operands`, `instr`, `decode`, `alu`, `program`, `terminator`, `control`, `exec`, `memory`, `gas`,
//! `blob`, `mem`.

pub mod alu;
pub mod blob;
pub mod control;
pub mod decode;
pub mod exec;
pub mod exec_mem;
pub mod gas;
pub mod gas_charge;
pub mod instr;
pub mod mem;
pub mod memory;
pub mod operands;
pub mod program;
pub mod psi_h;
pub mod psi_m;
pub mod terminator;

#[cfg(test)]
mod tests;
