//! Accumulation (GP v0.8.1 §12, Appendix B) as jam-lean's `JAM/Host/General.lean`,
//! `JAM/Accumulate.lean` and `JAM/Accumulation.lean` define it, written in the subset of Rust that
//! Aeneas translates. Proved equal to jam-lean in `lean/Refines/JamAccumulate/`.
//!
//! Every host function is generic over the memory it sees (`jam_pvm::mem::Mem`), so one proof
//! covers the interpreter's page memory and the recompiler's native region.
//!
//! Style: no `unsafe`, plain `while` loops, no iterator chains.

pub mod accumulation;
pub mod ctx;
pub mod handler;
pub mod host;
pub mod queue;
pub mod invoke;
pub mod outer;
pub mod psi_a;
pub mod delta;
pub mod seq;
pub mod stf;

#[cfg(test)]
mod outer_tests;
