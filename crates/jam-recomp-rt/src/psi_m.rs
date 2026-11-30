//! The argument invocation $\Psi_M$ on the native module (docs/recompiler-runtime.md §8): standard
//! program initialization $Y$ into the native memory, compile, install the code, the host-call
//! loop $\Psi_H$ from ϱ̃ = ⊥, then the result $R$. The same steps as `jam_pvm::psi_m::psi_m`, with
//! the native memory and the native host loop. Proved equal to jam-lean's `PVM.psiM` in
//! `lean/Refines/JamRecompRt/PsiM.lean` (`psi_m_native_spec`), given the trusted `NativeRuntime′`
//! about [`Runtime`] and the compiler's `CallSimulation`.

use crate::host_loop::{psi_h_native, Call, Ctx};
use crate::native_mem::NativeMem;
use crate::place::place_code;
use jam_pvm::blob::standard_init_into;
use jam_pvm::exec::Status;
use jam_pvm::mem::read_n;
use jam_pvm::psi_h::Host;
use jam_pvm::psi_m::{range_readable, InvOutput};
use jam_recomp_arm64::compile::compile;

/// The runtime: installs compiled code and makes native calls into it. `install` maps the code
/// (executable, not writable) and returns its base and the return address the exit stubs go to
/// (the trampoline's return label). Implemented by the trusted crate; its contract is
/// `NativeRuntime′`.
pub trait Runtime: Call {
    fn install(&mut self, code: &[u8]) -> (u64, u64);
}

/// $\Psi_M(\mathbf{p}, \imath, \varrho, \mathbf{a}, f, x)$ (GP v0.8.1 §A.8) on the recompiler: returns the
/// gas used and the output; the handler's context is `host`, updated in place. If $Y$ fails, the
/// result is $(0, \text{☇})$.
///
/// Refines `PVM.psiM` (under `NativeRuntime′` and the compiler's `CallSimulation`).
pub fn psi_m_native<R: Runtime, H: Host<NativeMem>>(
    rt: &mut R,
    b: &[u8],
    i: usize,
    gas: u64,
    a: &[u8],
    host: &mut H,
) -> (u64, InvOutput) {
    let mut mem = NativeMem::new();
    let (p, mut regs) = match standard_init_into(b, a, &mut mem) {
        Some(t) => t,
        None => return (0, InvOutput::Panic),
    };
    let m = compile(&p);
    let (code, exit) = rt.install(&m.code);
    // `NativeRuntime′` promises the code-only checks, so this branch is never taken under it.
    let pl = match place_code(&m, code, exit) {
        Some(pl) => pl,
        None => return (0, InvOutput::Panic),
    };
    let mut ctx = Ctx { w: [0; 22] };
    let (s, _pc, g, _ch) =
        psi_h_native(&p, &pl, rt, &mut ctx, &mut mem, i as u64, gas, false, &mut regs, host);
    // u = ϱ − ϱ′, as in `jam_pvm::psi_m::psi_m`.
    let u = if gas >= g { gas - g } else { 0 };
    match s {
        Status::Oog => (u, InvOutput::Oog),
        Status::Halt => {
            let (ad, n) = (regs[7], regs[8]);
            if range_readable(&mem, ad, n) {
                let mut out = Vec::new();
                read_n(&mem, ad as u32, n as usize, &mut out);
                (u, InvOutput::Ok(out))
            } else {
                (u, InvOutput::Ok(Vec::new()))
            }
        }
        _ => (u, InvOutput::Panic),
    }
}
