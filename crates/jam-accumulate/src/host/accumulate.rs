//! The accumulate host functions on the context $(x, y)$ (GP v0.8.1 Appendix B,
//! `sec:accumulatefunctions`; jam-lean's `JAM/Accumulate.lean`, namespace `JAM.AccHost`):
//! `write`, `checkpoint` and `yield`. The common rules are as for the general functions: charge $g$
//! first; with $\varrho < g$ the result is $\infty$ with all gas consumed and nothing else changed.
//!
//! Proved equal to jam-lean in `lean/Refines/JamAccumulate/Accumulate.lean`.

use jam_account::{effective_supervisor, threshold};
use jam_hash::Blake2b256;
use jam_pvm::mem::Mem;
use jam_pvm::program::Regs;
use jam_pvm::psi_h::HostStatus;

use super::general::{add_gas, charge, mem_gas, read_mem, FULL, HUH, NONE, OK, WHO};
use crate::ctx::{AccCtx, Implications};

/// $s$ for $\varphi = 2^{64} - 1$, otherwise $\varphi$ (the "own service" sentinel).
///
/// Refines `JAM.AccHost.tgt w s`.
pub fn tgt(w: u64, s: u32) -> u64 {
    if w == u64::MAX {
        s as u64
    } else {
        w
    }
}

/// $x_s \in \{d, E(\mathbf{d}, d)\}$: the accumulating service may make non-privileged changes to $d$.
///
/// Refines `JAM.AccHost.mayModify x d`.
pub fn may_modify(x: &Implications, d: u32) -> bool {
    x.id == d || x.id == effective_supervisor(&x.state.accounts, d)
}

/// $\Omega_W$, `write` = 5: set (or, for $v_Z = 0$, delete) the storage value of service
/// $d = \varphi_7$ under the key at $\varphi_8$ (length $\varphi_9$) to the octets at $\varphi_{10}$
/// (length $\varphi_{11}$). WHO if $d$ is not a service; HUH unless $x_s \in \{d, E(\mathbf{d}, d)\}$;
/// FULL if the footprint would not fit or $a_t > a_b + a_{b'}$; otherwise $\varphi'_7$ is the previous
/// value's length (NONE if none) and $d$ joins $x_\mathbf{w}$. The write is committed only after
/// those checks, so nothing is undone.
///
/// $g = \mathsf{M}_{W,c} + \mathcal{G}(\mathsf{M}_{W,k,\ell}, k_Z) + \mathcal{G}(\mathsf{M}_{W,v,\ell}, v_Z)$.
///
/// Refines `JAM.AccHost.write`.
pub fn host_write<Hs: Blake2b256, M: Mem>(gas: u64, regs: &mut Regs, m: &mut M, c: &mut AccCtx) -> (HostStatus, u64) {
    let (ko, kz, vo, vz) = (regs[8], regs[9], regs[10], regs[11]);
    let g = match add_gas(2442, mem_gas(3358, kz)) {
        None => None,
        Some(g) => add_gas(g, mem_gas(216, vz)),
    };
    match charge(gas, g) {
        None => (HostStatus::Oog, 0),
        Some(left) => {
            let k = match read_mem(m, ko, kz) {
                None => return (HostStatus::Panic, left),
                Some(k) => k,
            };
            let v = match read_mem(m, vo, vz) {
                None => return (HostStatus::Panic, left),
                Some(v) => v,
            };
            let d = tgt(regs[7], c.x.id);
            if d > u32::MAX as u64 {
                regs[7] = WHO;
                return (HostStatus::Cont, left);
            }
            let d = d as u32;
            let r = write_checked::<Hs>(&mut c.x, d, &k, &v);
            regs[7] = r;
            (HostStatus::Cont, left)
        }
    }
}

/// `write`'s checks and commit on $x$ for a service id $d$: WHO, HUH, FULL or the previous length.
fn write_checked<Hs: Blake2b256>(x: &mut Implications, d: u32, k: &[u8], v: &[u8]) -> u64 {
    let (key, counts, old, gratis, funds) = match x.state.accounts.get(&d) {
        None => return WHO,
        Some(a) => {
            let (key, counts) = a.storage_write_counts::<Hs>(k, v);
            let old = match a.entries.get(&key) {
                Some(o) => o.len() as u64,
                None => NONE,
            };
            // `u128` (D3-style): $a_b + a_{b'}$ against $a_t$, which is already `u128`.
            (key, counts, old, a.gratis, a.balance as u128 + a.supervisor_balance as u128)
        }
    };
    if !may_modify(x, d) {
        return HUH;
    }
    let (items, octets) = match counts {
        None => return FULL,
        Some(c) => c,
    };
    if threshold(items, octets, gratis) > funds {
        return FULL;
    }
    match x.state.accounts.get_mut(&d) {
        Some(a) => a.storage_commit(key, v, items, octets),
        None => return WHO,
    }
    x.modified.insert(d);
    old
}

/// $\Omega_C$, `checkpoint` = 19: $y' \equiv x$, $\varphi'_7 \equiv \varrho'$.
///
/// Refines `JAM.AccHost.checkpoint`.
pub fn host_checkpoint(gas: u64, regs: &mut Regs, c: &mut AccCtx) -> (HostStatus, u64) {
    match charge(gas, Some(103)) {
        None => (HostStatus::Oog, 0),
        Some(left) => {
            c.y = c.x.clone();
            regs[7] = left;
            (HostStatus::Cont, left)
        }
    }
}

/// $\Omega_{\text{♉}}$, `yield` = 27: $x'_y \equiv \mu_{\varphi_7 \dots + 32}$, $\varphi'_7 \equiv$ OK.
///
/// Refines `JAM.AccHost.yield`.
pub fn host_yield<M: Mem>(gas: u64, regs: &mut Regs, m: &mut M, c: &mut AccCtx) -> (HostStatus, u64) {
    match charge(gas, Some(98)) {
        None => (HostStatus::Oog, 0),
        Some(left) => match read_mem(m, regs[7], 32) {
            None => (HostStatus::Panic, left),
            Some(hv) => {
                let mut h = [0u8; 32];
                let mut i = 0;
                while i < 32 {
                    h[i] = hv[i];
                    i += 1;
                }
                c.x.yield_ = Some(h);
                regs[7] = OK;
                (HostStatus::Cont, left)
            }
        },
    }
}
