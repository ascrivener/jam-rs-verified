//! The recompiler runtime (docs/recompiler-runtime.md, piece 4), the part Aeneas extracts and the
//! Lean proofs cover: placement (`place`), the native memory (`native_mem`), the host loop Ψ_H
//! (`host_loop`), Ψ_M (`psi_m`) and the `Invoke` instance for accumulation (`invoke`). The trusted part (code installation and the call into native
//! code, the traits `Runtime` and `Call`) is a separate crate.
//!
//! Style as in `jam-pvm`: no `unsafe`, plain `while` loops, no iterator chains.

pub mod host_loop;
pub mod invoke;
pub mod native_mem;
pub mod place;
pub mod psi_m;

#[cfg(test)]
mod tests;
