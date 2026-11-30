//! $F$, the accumulate host-call handler (GP v0.8.1 eq. `accinvocation`; jam-lean's
//! `JAM.AccHost.dispatch` and `JAM.accHostFn`): dispatch on the host-call id to the general and the
//! accumulate host functions, over the context $(x, y)$ and the invocation's environment.
//!
//! Proved to simulate jam-lean's `accHostFn` in `lean/Refines/JamAccumulate/Handler.lean`.

use core::marker::PhantomData;

use jam_account::ServiceAccount;
use jam_hash::Blake2b256;
use jam_pvm::mem::Mem;
use jam_pvm::program::Regs;
use jam_pvm::psi_h::{Host, HostStatus};
use jam_work::{AccumulateInput, Params};

use crate::ctx::AccCtx;
use crate::host::accumulate::*;
use crate::host::general::{host_fetch, host_gas, host_grow_heap, host_info, host_lookup, host_read, WHAT};

/// The environment of one accumulate invocation, fixed while it runs (jam-lean's `AccEnv`): the
/// protocol parameters, the timeslot, the entropy $\eta'_0$, the inputs $\mathbf{i}$ and the code.
pub struct AccEnv {
    pub params: Params,
    pub slot: u32,
    pub entropy: [u8; 32],
    pub inputs: Vec<AccumulateInput>,
    pub code: Vec<u8>,
}

/// $F$ with its state: the environment and the context $(x, y)$. `Hs` is the hash $\mathcal{H}$.
pub struct AccHandler<Hs> {
    pub env: AccEnv,
    pub ctx: AccCtx,
    pub hasher: PhantomData<Hs>,
}

/// $\Omega_L$, $\Omega_R$ or $\Omega_I$ (`which` = 3, 4, 6) on $x_s = \mathbf{d}[x_s]$. $x_s$ is always an
/// account in $\Psi_A$ (`SelfInv`); without one the call panics, a path jam-lean reaches only from a
/// context $\Psi_A$ never builds.
fn general_on_self<Hs: Blake2b256, M: Mem>(which: u64, gas: u64, regs: &mut Regs, m: &mut M, c: &AccCtx) -> (HostStatus, u64) {
    let d = &c.x.state.accounts;
    let me: &ServiceAccount = match d.get(&c.x.id) {
        None => return (HostStatus::Panic, gas),
        Some(a) => a,
    };
    if which == 3 {
        host_lookup(gas, regs, m, me, d)
    } else if which == 4 {
        host_read::<Hs, M>(gas, regs, m, me, d)
    } else {
        host_info(gas, regs, m, me, d)
    }
}

/// An unknown host-call id: charge $\mathsf{M}_\emptyset = 1000$; $\varphi'_7 = $ WHAT.
fn host_unknown(gas: u64, regs: &mut Regs) -> (HostStatus, u64) {
    regs[7] = WHAT;
    if gas < 1000 {
        (HostStatus::Oog, 0)
    } else {
        (HostStatus::Cont, gas - 1000)
    }
}

/// $F$ on host-call id `n` (jam-lean's `AccHost.dispatch`).
pub fn dispatch<Hs: Blake2b256, M: Mem>(env: &AccEnv, c: &mut AccCtx, n: u64, gas: u64, regs: &mut Regs, m: &mut M) -> (HostStatus, u64) {
    if n == 0 {
        host_gas(gas, regs)
    } else if n == 1 {
        host_grow_heap(gas, regs, m, &env.code)
    } else if n == 2 {
        host_fetch(gas, regs, m, &env.params, &env.entropy, &env.inputs)
    } else if n == 3 || n == 4 || n == 6 {
        general_on_self::<Hs, M>(n, gas, regs, m, c)
    } else if n == 5 {
        host_write::<Hs, M>(gas, regs, m, c)
    } else if n == 16 {
        host_bless(gas, regs, m, &env.params, c)
    } else if n == 17 {
        host_assign(gas, regs, m, &env.params, c)
    } else if n == 18 {
        host_designate(gas, regs, m, &env.params, c)
    } else if n == 19 {
        host_checkpoint(gas, regs, c)
    } else if n == 20 {
        host_new::<Hs, M>(gas, regs, m, env.slot, c)
    } else if n == 21 {
        host_upgrade(gas, regs, m, c)
    } else if n == 22 {
        host_transfer(gas, regs, m, &env.params, c)
    } else if n == 23 {
        host_eject(gas, regs, env.slot, c)
    } else if n == 24 {
        host_query::<Hs, M>(gas, regs, m, c)
    } else if n == 25 {
        host_solicit::<Hs, M>(gas, regs, m, env.slot, c)
    } else if n == 26 {
        host_forget::<Hs, M>(gas, regs, m, env.slot, &env.params, c)
    } else if n == 27 {
        host_yield(gas, regs, m, c)
    } else if n == 28 {
        host_provide::<Hs, M>(gas, regs, m, c)
    } else if n == 29 {
        host_supervisor(gas, regs, c)
    } else {
        host_unknown(gas, regs)
    }
}

impl<Hs: Blake2b256, M: Mem> Host<M> for AccHandler<Hs> {
    fn call(&mut self, h: u64, gas: u64, regs: &mut Regs, mem: &mut M) -> (HostStatus, u64) {
        dispatch::<Hs, M>(&self.env, &mut self.ctx, h, gas, regs, mem)
    }
}
