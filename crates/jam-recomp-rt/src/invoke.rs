//! The recompiler as an [`Invoke`] instance: accumulation runs service code through
//! `jam_accumulate::invoke::Invoke`, and [`Recomp`] serves it with Ψ_M on the native runtime
//! ([`psi_m_native`]) over the native memory. Its contract, `Refines.JamAccumulate.InvokeRefines`
//! through `nativeRel`, is proved in `lean/Refines/JamRecompRt/Invoke.lean` (`invokeRefines_recomp`),
//! given the trusted `NativeRuntime′` about the runtime and the target compiler's `CompilerOK`.

use crate::native_mem::NativeMem;
use crate::psi_m::{psi_m_native, Runtime};
use jam_accumulate::invoke::Invoke;
use jam_pvm::psi_h::Host;
use jam_pvm::psi_m::InvOutput;

/// The recompiler over the runtime `rt` (code installation and native calls).
pub struct Recomp<R: Runtime> {
    pub rt: R,
}

impl<R: Runtime> Invoke<NativeMem> for Recomp<R> {
    fn invoke<H: Host<NativeMem>>(&mut self, b: &[u8], i: usize, gas: u64, a: &[u8], host: &mut H) -> (u64, InvOutput) {
        psi_m_native(&mut self.rt, b, i, gas, a, host)
    }
}
