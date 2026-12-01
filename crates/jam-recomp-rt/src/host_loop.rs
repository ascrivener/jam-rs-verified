//! The host-call loop $\Psi_H^\ast$ around the native module (docs/recompiler-runtime.md §3, piece 4,
//! part 2): write (ı, ϱ, ϱ̃, φ) and the entry address to the context block, make the native call,
//! read the exit back; on a host call, run the handler over the native memory and re-enter at
//! ı + 1 + skip(ı) with ϱ̃ kept. Proved equal to jam-lean's `PVM.psiHStar` in
//! `lean/Refines/JamRecompRt/HostLoop.lean` (`psi_h_native_spec`), given the trusted `NativeCallAt`
//! about [`Call`] and the compiled module's `CallSimulation`.

use crate::native_mem::NativeMem;
use crate::place::Placed;
use jam_pvm::blob::{parse, v_blob};
use jam_pvm::control::next;
use jam_pvm::exec::Status;
use jam_pvm::program::{Program, Regs};
use jam_pvm::psi_h::{Host, HostStatus};

/// The context block: words 0–19 are `RecompilerCore`'s (`ctxWords` = 20): 0 kind, 1 payload, 2 ı,
/// 3 ϱ, 4 ϱ̃, 5–17 φ, 18 the native entry. Words 20–21 belong to the trusted trampoline (20 holds
/// its saved stack pointer). They lie outside the region the native code may write, so the core's
/// `Segment` preserves them, and no proof here reads them.
pub struct Ctx {
    pub w: [u64; 22],
}

/// One native call: the trampoline (the buffers' addresses in X20–X23, the return address in X24)
/// into the entry stub at `call_addr` (`Placed::call`), up to the first return. `dj` is the
/// relocated djump table (`Placed::djump`), which the native code reads at the djump base.
/// Implemented by the trusted crate; its contract is `NativeCallAt`.
pub trait Call {
    fn call(&mut self, mem: &mut NativeMem, ctx: &mut Ctx, dj: &[u64], call_addr: u64);
}

/// The native entry for (ϱ̃, ı): the no-charge or charging entry, or the panic stub past the tables
/// (`RecompilerCore.Layout.entry` of the placed layout).
fn entry(pl: &Placed, ch: bool, i: u64) -> u64 {
    if ch {
        if i < pl.entry_l.len() as u64 {
            pl.entry_l[i as usize]
        } else {
            pl.panic
        }
    } else if i < pl.entry_c.len() as u64 {
        pl.entry_c[i as usize]
    } else {
        pl.panic
    }
}

/// The exit status from its two context words (`RecompilerCore.statusWords`, inverted).
fn decode_status(kind: u64, payload: u64) -> Status {
    match kind {
        0 => Status::Cont,
        1 => Status::Halt,
        3 => Status::Oog,
        4 => Status::Fault(payload),
        5 => Status::Host(payload),
        _ => Status::Panic,
    }
}

/// One native call from (ı, ϱ, ϱ̃, φ): returns (ε, ı, ϱ, ϱ̃) and updates φ, the memory and the block.
fn call_once<C: Call>(
    pl: &Placed,
    c: &mut C,
    ctx: &mut Ctx,
    mem: &mut NativeMem,
    i: u64,
    gas: u64,
    ch: bool,
    regs: &mut Regs,
) -> (Status, u64, u64, bool) {
    ctx.w[2] = i;
    ctx.w[3] = gas;
    ctx.w[4] = if ch { 1 } else { 0 };
    let mut k: usize = 0;
    while k < 13 {
        ctx.w[5 + k] = regs[k];
        k += 1;
    }
    ctx.w[18] = entry(pl, ch, i);
    c.call(mem, ctx, &pl.djump, pl.call);
    let mut k: usize = 0;
    while k < 13 {
        regs[k] = ctx.w[5 + k];
        k += 1;
    }
    (decode_status(ctx.w[0], ctx.w[1]), ctx.w[2], ctx.w[3], ctx.w[4] != 0)
}

/// The loop, with the program parsed (`None` if the blob does not parse or fails 𝔳_blob: the
/// module is then the stubs-only one and never reports ħ). A loop, not recursion: the number of
/// host calls is chosen by the program, so a recursive form could overflow the stack.
#[allow(clippy::too_many_arguments)]
fn run<C: Call, H: Host<NativeMem>>(
    prog: Option<Program>,
    pl: &Placed,
    c: &mut C,
    ctx: &mut Ctx,
    mem: &mut NativeMem,
    i: u64,
    gas: u64,
    ch: bool,
    regs: &mut Regs,
    host: &mut H,
) -> (Status, u64, u64, bool) {
    let mut i = i;
    let mut gas = gas;
    let mut ch = ch;
    loop {
        let (s, pc, g, ch2) = call_once(pl, c, ctx, mem, i, gas, ch, regs);
        match s {
            Status::Host(h) => match prog {
                None => return (Status::Panic, pc, g, ch2),
                Some(p) => {
                    let (hs, g2) = host.call(h, g, regs, mem);
                    match hs {
                        HostStatus::Cont => {
                            i = next(p, pc as usize) as u64;
                            gas = g2;
                            ch = ch2;
                        }
                        HostStatus::Panic => return (Status::Panic, pc, g2, ch2),
                        HostStatus::Oog => return (Status::Oog, pc, g2, ch2),
                    }
                }
            },
            _ => return (s, pc, g, ch2),
        }
    }
}

/// $\Psi_H^\ast(p, \imath, \varrho, \tilde\varrho, \varphi, \mu, f, x)$ on the native module `pl` compiled
/// from `p`, with μ in `mem`. Returns (ε, ı, ϱ, ϱ̃) and updates φ, `mem` and the handler in place.
///
/// Refines `PVM.psiHStar` (under `NativeCallAt` and `CallSimulation`).
#[allow(clippy::too_many_arguments)]
pub fn psi_h_native<C: Call, H: Host<NativeMem>>(
    p: &[u8],
    pl: &Placed,
    c: &mut C,
    ctx: &mut Ctx,
    mem: &mut NativeMem,
    i: u64,
    gas: u64,
    ch: bool,
    regs: &mut Regs,
    host: &mut H,
) -> (Status, u64, u64, bool) {
    match parse(p) {
        None => run(None, pl, c, ctx, mem, i, gas, ch, regs, host),
        Some(b) => {
            let prog = b.as_program();
            if v_blob(prog.code, prog.mask) {
                run(Some(prog), pl, c, ctx, mem, i, gas, ch, regs, host)
            } else {
                run(None, pl, c, ctx, mem, i, gas, ch, regs, host)
            }
        }
    }
}
