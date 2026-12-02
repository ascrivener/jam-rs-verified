//! The host-call invocation $\Psi_H$ (GP v0.8.1 §A.6; jam-lean's `PVM.psiHStar` and `PVM.psiH`),
//! parametric over the host-call handler. Proved equal to jam-lean in
//! `lean/Refines/JamPvm/PsiH.lean`.

use crate::blob::{parse, v_blob};
use crate::control::next;
use crate::exec::{psi, run_cached, set, Status};
use crate::instr::Reg;
use crate::mem::Mem;
use crate::memory::Memory;
use crate::program::{Program, Regs};

/// The exit reasons a host-call handler may give: $\{\blacktriangleright, \text{☇}, \infty\}$ (GP v0.8.1 §A.6; jam-lean's
/// `PVM.HostStatus`). A handler cannot halt the machine.
pub enum HostStatus {
    /// $\blacktriangleright$: continue after the host call.
    Cont,
    /// ☇: panic.
    Panic,
    /// $\infty$: out of gas.
    Oog,
}

/// A host-call handler $f \in \contextmutator{X}$ (GP v0.8.1 §A.6), its context $x$ being `self`, over
/// any memory `M` implementing [`Mem`]: the interpreter's page memory, or the recompiler's native
/// region. A handler written as `impl<M: Mem> Host<M>` serves both.
pub trait Host<M: Mem> {
    /// Host call `h` with gas `gas`: may change `regs`, `mem` and `self`; returns the exit reason and
    /// the gas left.
    fn call(&mut self, h: u64, gas: u64, regs: &mut Regs, mem: &mut M) -> (HostStatus, u64);
}

/// $\Psi_H^{\ast}(p, \imath, \varrho, \tilde\varrho, \varphi, \mu, f, x)$ (GP v0.8.1 §A.6): run $\Psi$; on a host call, run the handler,
/// and continue after the call if it says $\blacktriangleright$. Returns $(\varepsilon, \imath, \varrho, \tilde\varrho)$ and updates
/// `regs`, `mem` and `host` in place.
///
/// The blob is parsed and $\mathfrak{v}_{\text{blob}}$ checked once, up front (neither depends on $\imath$); the loop
/// then runs the program directly (`exec::run`) and re-enters at $\imath' + 1 + \text{skip}(\imath')$ of that
/// program. A blob that does not parse, or fails $\mathfrak{v}_{\text{blob}}$, makes $\Psi$ panic, with no host call.
///
/// There is no fuel: the loop terminates because every handler of the paper never returns more gas
/// than it was given (jam-lean's `HostFn.GasNonIncreasing`, a hypothesis of the theorem). A handler
/// that increases gas could make it loop forever; the handlers this crate will use are themselves
/// proved.
///
/// Refines `PVM.psiHStar`.
pub fn psi_h_star<H: Host<Memory>>(
    p: &[u8],
    i: usize,
    gas: u64,
    charged: bool,
    regs: &mut Regs,
    mem: &mut Memory,
    host: &mut H,
) -> (Status, usize, u64, bool) {
    let buf = match parse(p) {
        Some(b) => b,
        None => return psi(p, i, gas, charged, regs, mem),
    };
    let prog = buf.as_program();
    if !v_blob(prog.code, prog.mask) {
        return psi(p, i, gas, charged, regs, mem);
    }
    psi_h_run(prog, i, gas, charged, regs, mem, host)
}

/// $\Psi_H^{\ast}$ on a parsed program that passes $\mathfrak{v}_{\text{blob}}$, with an empty cache of block
/// costs (every entry 0, "unknown") for the whole invocation, host calls included.
fn psi_h_run<H: Host<Memory>>(
    prog: Program,
    i: usize,
    gas: u64,
    charged: bool,
    regs: &mut Regs,
    mem: &mut Memory,
    host: &mut H,
) -> (Status, usize, u64, bool) {
    let cache = vec![0u64; prog.code.len()];
    psi_h_run_cached(prog, cache, i, gas, charged, regs, mem, host)
}

/// The loop of $\Psi_H^{\ast}$, running $\Psi$ through `run_cached` and keeping the cache across host calls
/// (a handler cannot change the program). A loop, not recursion: the number of host calls is chosen
/// by the program, so a recursive form could overflow the stack.
#[allow(clippy::too_many_arguments)]
fn psi_h_run_cached<H: Host<Memory>>(
    prog: Program,
    cache: Vec<u64>,
    i: usize,
    gas: u64,
    charged: bool,
    regs: &mut Regs,
    mem: &mut Memory,
    host: &mut H,
) -> (Status, usize, u64, bool) {
    let mut cache = cache;
    let mut i = i;
    let mut gas = gas;
    let mut charged = charged;
    loop {
        let ((s, pc, g, ch), cache1) = run_cached(prog, cache, i, gas, charged, regs, mem);
        match s {
            Status::Host(h) => {
                let (hs, g2) = host.call(h, g, regs, mem);
                match hs {
                    HostStatus::Cont => {
                        cache = cache1;
                        i = next(prog, pc);
                        gas = g2;
                        charged = ch;
                    }
                    HostStatus::Panic => return (Status::Panic, pc, g2, ch),
                    HostStatus::Oog => return (Status::Oog, pc, g2, ch),
                }
            }
            _ => return (s, pc, g, ch),
        }
    }
}

/// $\Psi_H(p, \imath, \varrho, \varphi, \mu, f, x) = \Psi_H^{\ast}(p, \imath, \varrho, \bot, \varphi, \mu, f, x)$ (GP v0.8.1 §A.6).
///
/// Refines `PVM.psiH`.
pub fn psi_h<H: Host<Memory>>(
    p: &[u8],
    i: usize,
    gas: u64,
    regs: &mut Regs,
    mem: &mut Memory,
    host: &mut H,
) -> (Status, usize, u64, bool) {
    psi_h_star(p, i, gas, false, regs, mem, host)
}

/// A handler that continues and changes nothing: the satisfiability witness of the theorem's
/// handler hypotheses.
pub struct NullHost;

impl<M: Mem> Host<M> for NullHost {
    fn call(&mut self, _h: u64, gas: u64, _regs: &mut Regs, _mem: &mut M) -> (HostStatus, u64) {
        (HostStatus::Cont, gas)
    }
}

/// A handler that always panics, keeping the gas: a second witness, for the non-continuing exit.
pub struct PanicHost;

impl<M: Mem> Host<M> for PanicHost {
    fn call(&mut self, _h: u64, gas: u64, _regs: &mut Regs, _mem: &mut M) -> (HostStatus, u64) {
        (HostStatus::Panic, gas)
    }
}

/// A handler that changes everything a handler may change: it charges 10 gas (saturating at 0),
/// sets $\varphi_7 := h$, writes octet 1 at address 0, counts its calls in its context, and continues.
/// The witness that the theorem's handler hypotheses admit a handler touching gas, registers, memory
/// and context (`Refines.JamPvm.counting_host_refines`, which needs `h64` because the write does).
pub struct CountingHost {
    /// Number of host calls so far (wrapping).
    pub calls: u64,
}

impl<M: Mem> Host<M> for CountingHost {
    fn call(&mut self, h: u64, gas: u64, regs: &mut Regs, mem: &mut M) -> (HostStatus, u64) {
        let g = if gas >= 10 { gas - 10 } else { 0 };
        *regs = set(*regs, Reg::R7, h);
        mem.write(0, 1);
        self.calls = self.calls.wrapping_add(1);
        (HostStatus::Cont, g)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::gas::block_cost;

    /// The blob of code `[ecalli 5; trap]`: E(|j|) = 0, z = 0, E(|c|) = 3, c, k = 0b101.
    const BLOB: [u8; 7] = [0, 0, 3, 10, 5, 0, 0b101];

    fn cost() -> u64 {
        let code = [10u8, 5, 0];
        let mask = [true, false, true];
        block_cost(&Program { code: &code, mask: &mask, jump_table: &[] }, 0)
    }

    /// A handler that counts its calls, remembers the call number and charges one unit of gas.
    struct Count {
        calls: u64,
        last: u64,
    }

    impl Host<Memory> for Count {
        fn call(&mut self, h: u64, gas: u64, regs: &mut Regs, _mem: &mut Memory) -> (HostStatus, u64) {
            self.calls += 1;
            self.last = h;
            regs[7] = 42;
            (HostStatus::Cont, gas.saturating_sub(1))
        }
    }

    struct OutOfGas;

    impl Host<Memory> for OutOfGas {
        fn call(&mut self, _h: u64, gas: u64, _regs: &mut Regs, _mem: &mut Memory) -> (HostStatus, u64) {
            (HostStatus::Oog, gas)
        }
    }

    /// Regression: many host calls on a 2 MB stack. The blob `[ecalli 5; jump −2]` loops on the host
    /// call until the gas runs out; a recursive `psi_h_run` (one frame per host call) overflowed
    /// this stack.
    #[test]
    fn many_host_calls_on_small_stack() {
        // E(|j|) = 0, z = 0, E(|c|) = 4, c = [ecalli 5, jump −2], k = 0b0101.
        const LOOP: [u8; 8] = [0, 0, 4, 10, 5, 40, 0xfe, 0b0101];
        let (s, calls) = std::thread::Builder::new()
            .stack_size(2 * 1024 * 1024)
            .spawn(|| {
                let mut regs = [0u64; 13];
                let mut mem = Memory::empty();
                let mut host = Count { calls: 0, last: 0 };
                let (s, _, _, _) = psi_h(&LOOP, 0, 20_000_000, &mut regs, &mut mem, &mut host);
                (s, host.calls)
            })
            .unwrap()
            .join()
            .expect("psi_h overflowed a 2 MB stack");
        assert!(matches!(s, Status::Oog));
        assert!(calls > 100_000, "{calls}");
    }

    /// `ecalli` exits to the handler; continuing runs on to `trap`.
    #[test]
    fn continue_after_host_call() {
        let mut regs = [0u64; 13];
        let mut mem = Memory::empty();
        let mut host = Count { calls: 0, last: 0 };
        let (s, pc, g, _) = psi_h(&BLOB, 0, 1000, &mut regs, &mut mem, &mut host);
        assert!(matches!(s, Status::Panic));
        assert_eq!(pc, 0);
        assert_eq!((host.calls, host.last), (1, 5));
        assert_eq!(regs[7], 42);
        assert_eq!(g, 1000 - cost() - 1);
    }

    #[test]
    fn null_host_continues() {
        let mut regs = [0u64; 13];
        let mut mem = Memory::empty();
        let (s, _, g, _) = psi_h(&BLOB, 0, 1000, &mut regs, &mut mem, &mut NullHost);
        assert!(matches!(s, Status::Panic));
        assert_eq!(g, 1000 - cost());
    }

    /// A handler's ☇ and ∞ end Ψ_H at the call, with the handler's gas.
    #[test]
    fn handler_panic_and_oog_stop_at_the_call() {
        let mut regs = [0u64; 13];
        let mut mem = Memory::empty();
        let (s, pc, g, ch) = psi_h(&BLOB, 0, 1000, &mut regs, &mut mem, &mut PanicHost);
        assert!(matches!(s, Status::Panic));
        assert_eq!((pc, g, ch), (0, 1000 - cost(), true));
        let (s, pc, _, _) = psi_h(&BLOB, 0, 1000, &mut regs, &mut mem, &mut OutOfGas);
        assert!(matches!(s, Status::Oog));
        assert_eq!(pc, 0);
    }

    /// `CountingHost` charges 10 gas (0 below 10), sets φ7 := h, writes octet 1 at 0 and counts.
    #[test]
    fn counting_host_changes_gas_regs_mem_and_context() {
        let mut regs = [0u64; 13];
        let mut mem = Memory::empty();
        let mut host = CountingHost { calls: u64::MAX };
        assert!(matches!(host.call(9, 25, &mut regs, &mut mem), (HostStatus::Cont, 15)));
        assert_eq!((regs[7], mem.read(0), host.calls), (9, 1, 0));
        assert!(matches!(host.call(3, 10, &mut regs, &mut mem), (HostStatus::Cont, 0)));
        assert!(matches!(host.call(3, 9, &mut regs, &mut mem), (HostStatus::Cont, 0)));
        assert_eq!((regs[7], host.calls), (3, 2));
        let mut regs = [0u64; 13];
        let mut mem = Memory::empty();
        let mut host = CountingHost { calls: 0 };
        let (s, pc, g, _) = psi_h(&BLOB, 0, 1000, &mut regs, &mut mem, &mut host);
        assert!(matches!(s, Status::Panic));
        assert_eq!((pc, g, regs[7], host.calls, mem.read(0)), (0, 1000 - cost() - 10, 5, 1, 1));
    }

    /// No host call: Ψ_H is Ψ (out of gas before the block).
    #[test]
    fn no_host_call() {
        let mut regs = [0u64; 13];
        let mut mem = Memory::empty();
        let mut host = Count { calls: 0, last: 0 };
        let (s, _, _, _) = psi_h(&BLOB, 0, 0, &mut regs, &mut mem, &mut host);
        assert!(matches!(s, Status::Oog));
        assert_eq!(host.calls, 0);
    }

    /// A blob that does not parse: Ψ panics, with no host call.
    #[test]
    fn unparsable_blob() {
        let mut regs = [0u64; 13];
        let mut mem = Memory::empty();
        let mut host = Count { calls: 0, last: 0 };
        let (s, pc, g, ch) = psi_h(&[0xff], 0, 1000, &mut regs, &mut mem, &mut host);
        assert!(matches!(s, Status::Panic));
        assert_eq!((pc, g, ch, host.calls), (0, 1000, false, 0));
    }

    /// A blob that parses but fails 𝔳_blob (code `[ecalli 5]` does not end in a terminator).
    #[test]
    fn invalid_blob() {
        let mut regs = [0u64; 13];
        let mut mem = Memory::empty();
        let mut host = Count { calls: 0, last: 0 };
        let (s, _, _, _) = psi_h(&[0, 0, 2, 10, 5, 0b01], 0, 1000, &mut regs, &mut mem, &mut host);
        assert!(matches!(s, Status::Panic));
        assert_eq!(host.calls, 0);
    }

    /// A handler that charges 7 units, then stops with ☇ (`oog = false`) or ∞ (`oog = true`).
    struct ChargeThenStop {
        oog: bool,
    }

    impl Host<Memory> for ChargeThenStop {
        fn call(&mut self, _h: u64, gas: u64, _regs: &mut Regs, _mem: &mut Memory) -> (HostStatus, u64) {
            (if self.oog { HostStatus::Oog } else { HostStatus::Panic }, gas - 7)
        }
    }

    /// A handler's ☇ or ∞ returns the gas the handler left, not the gas before the call.
    #[test]
    fn handler_stop_returns_handler_gas() {
        for oog in [false, true] {
            let mut regs = [0u64; 13];
            let mut mem = Memory::empty();
            let (s, _, g, _) = psi_h(&BLOB, 0, 1000, &mut regs, &mut mem, &mut ChargeThenStop { oog });
            assert_eq!(matches!(s, Status::Oog), oog);
            assert_eq!(g, 1000 - cost() - 7);
        }
    }

    /// Code `[ecalli 5; load_imm r7, 9; trap]`, k = 0b100101: continuing re-enters at
    /// ı' + 1 + skip(ı') = 2, so `load_imm` runs. Re-entering at ı' + 1 would land inside `ecalli`'s
    /// immediate and panic with r7 unset.
    #[test]
    fn continue_reenters_after_the_immediate() {
        let blob = [0u8, 0, 6, 10, 5, 51, 7, 9, 0, 0b100101];
        let mut regs = [0u64; 13];
        let mut mem = Memory::empty();
        let (s, _, _, _) = psi_h(&blob, 0, 1000, &mut regs, &mut mem, &mut NullHost);
        assert!(matches!(s, Status::Panic));
        assert_eq!(regs[7], 9);
    }

    /// Ψ_H's fallback is Ψ's: an unparsable or invalid blob gives ☇ at index 0 with ⊥ charged,
    /// whatever index and charged flag Ψ_H was entered with.
    #[test]
    fn fallback_resets_index_and_charged() {
        for blob in [&[0xffu8][..], &[0, 0, 2, 10, 5, 0b01][..]] {
            let mut regs = [0u64; 13];
            let mut mem = Memory::empty();
            let mut host = Count { calls: 0, last: 0 };
            let (s, pc, g, ch) = psi_h_star(blob, 3, 1000, true, &mut regs, &mut mem, &mut host);
            assert!(matches!(s, Status::Panic));
            assert_eq!((pc, g, ch, host.calls), (0, 1000, false, 0));
        }
    }
}
