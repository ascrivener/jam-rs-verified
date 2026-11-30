//! The argument invocation $\Psi_M$ (GP v0.8.1 §A.8; jam-lean's `PVM.psiM`): standard program
//! initialization $Y$, the host-call invocation $\Psi_H$, and the extraction of the result. Proved equal to
//! jam-lean in `lean/Refines/JamPvm/PsiM.lean`. Owner: PVM lead.

use crate::blob::standard_init;
use crate::exec::Status;
use crate::mem::{read_n, Mem};
use crate::memory::{Memory, PAGE_SIZE};
use crate::psi_h::{psi_h, Host};

/// The output of $\Psi_M$: a blob, ☇ or $\infty$ (jam-lean's `PVM.InvOutput`).
pub enum InvOutput {
    /// The octets the program returned.
    Ok(Vec<u8>),
    /// ☇.
    Panic,
    /// $\infty$.
    Oog,
}

/// $\mathbb{N}_{a \dots+n} \subseteq \mathbb{V}_\mu$: every octet of the range is readable, checked page by page.
///
/// Generic over [`Mem`], so the recompiler's native memory uses it too.
///
/// Refines `PVM.Memory.rangeReadable`.
pub fn range_readable<M: Mem>(mem: &M, a: u64, n: u64) -> bool {
    if n == 0 {
        return true;
    }
    if a > (1u64 << 32) || n > (1u64 << 32) - a {
        return false;
    }
    let page = PAGE_SIZE as u64;
    let last = (a + n - 1) / page;
    let mut k = a / page;
    while k <= last {
        if !mem.readable((k * page) as u32) {
            return false;
        }
        k += 1;
    }
    true
}

/// $\Psi_M(\mathbf{p}, \imath, \varrho, \mathbf{a}, f, x)$ (GP v0.8.1 §A.8): $Y(\mathbf{p}, \mathbf{a})$, then $\Psi_H$ from $\imath$ with gas $\varrho$, then
/// $R$. Returns the gas used $u = \varrho - \varrho'$ and the output; the handler's context is `host`, updated
/// in place. If $Y$ fails, the result is $(0, \text{☇})$. On $\blacksquare$ the output is $\mu'[\varphi'_7 \dots+\varphi'_8]$ if that range
/// is readable, and the empty blob otherwise.
///
/// Refines `PVM.psiM`.
pub fn psi_m<H: Host<Memory>>(b: &[u8], i: usize, gas: u64, a: &[u8], host: &mut H) -> (u64, InvOutput) {
    let (p, mut regs, mut ram) = match standard_init(b, a) {
        Some(t) => t,
        None => return (0, InvOutput::Panic),
    };
    let (s, _pc, g, _ch) = psi_h(&p, i, gas, &mut regs, &mut ram, host);
    // u = ϱ − ϱ′. The `else` branch is dead when the handler never adds gas (`hf`), but keeps the
    // result equal to jam-lean's truncating `Nat` subtraction for any handler.
    let u = if gas >= g { gas - g } else { 0 };
    match s {
        Status::Oog => (u, InvOutput::Oog),
        Status::Halt => {
            let (ad, n) = (regs[7], regs[8]);
            if range_readable(&ram, ad, n) {
                let mut out = Vec::new();
                read_n(&ram, ad as u32, n as usize, &mut out);
                (u, InvOutput::Ok(out))
            } else {
                (u, InvOutput::Ok(Vec::new()))
            }
        }
        _ => (u, InvOutput::Panic),
    }
}
