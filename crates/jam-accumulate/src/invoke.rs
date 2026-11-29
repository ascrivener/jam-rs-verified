//! $\Psi_M$ as a parameter: accumulation runs service code through any [`Invoke`] instance, so the same
//! Rust and the same proofs serve the interpreter (now) and the recompiler (later).
//!
//! The contract an instance must meet is `Refines.JamAccumulate.InvokeRefines`: for every handler
//! that refines a jam-lean host function and never increases gas, `invoke` returns jam-lean's
//! $\Psi_M$ (gas left, output and the handler's context). The interpreter meets it
//! (`invokeRefines_interp`).

use jam_pvm::mem::Mem;
use jam_pvm::memory::Memory;
use jam_pvm::psi_h::Host;
use jam_pvm::psi_m::{psi_m, InvOutput};

/// A PVM invocation $\Psi_M(\mathbf{b}, \imath, \varrho, \mathbf{a}, f, x)$ over memory `M`: blob `b`, entry `i`,
/// gas `gas`, argument `a`, handler `host` (its context $x$ being the handler itself). Returns the gas
/// left and the output.
pub trait Invoke<M: Mem> {
    fn invoke<H: Host<M>>(&mut self, b: &[u8], i: usize, gas: u64, a: &[u8], host: &mut H) -> (u64, InvOutput);
}

/// The proved interpreter, `jam_pvm::psi_m::psi_m`, on the page memory.
pub struct Interp;

impl Invoke<Memory> for Interp {
    fn invoke<H: Host<Memory>>(&mut self, b: &[u8], i: usize, gas: u64, a: &[u8], host: &mut H) -> (u64, InvOutput) {
        psi_m(b, i, gas, a, host)
    }
}
