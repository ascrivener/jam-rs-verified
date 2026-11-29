//! The recompiler runtime (docs/recompiler-runtime.md, piece 4), the part Aeneas extracts and the
//! Lean proofs cover: placement (`place`) and the native memory (`native_mem`) now; the host loop Ψ_H and Ψ_M come next. The trusted
//! part (code installation and the call into native code) is a separate crate.
//!
//! Style as in `jam-pvm`: no `unsafe`, plain `while` loops, no iterator chains.

pub mod host_loop;
pub mod native_mem;
pub mod place;

#[cfg(test)]
mod tests;
