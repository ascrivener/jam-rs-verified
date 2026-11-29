//! The accumulate host functions on the context $(x, y)$ (GP v0.8.1 Appendix B,
//! `sec:accumulatefunctions`; jam-lean's `JAM/Accumulate.lean`, namespace `JAM.AccHost`):
//! `write`, `checkpoint`, `yield`, and the privileged `bless`, `assign` and `designate`. The common rules are as for the general functions: charge $g$
//! first; with $\varrho < g$ the result is $\infty$ with all gas consumed and nothing else changed.
//!
//! Proved equal to jam-lean in `lean/Refines/JamAccumulate/Accumulate.lean`.

use jam_account::{effective_supervisor, threshold, Hasher};
use jam_pvm::mem::Mem;
use jam_pvm::program::Regs;
use jam_pvm::psi_h::HostStatus;

use super::general::{add_gas, charge, mem_gas, read_mem, CORE, FULL, HUH, NONE, OK, WHO};
use crate::ctx::{AccCtx, Implications};
use jam_codec::decode_le;
use jam_collections::SortedMap;
use jam_work::Params;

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
pub fn host_write<Hs: Hasher, M: Mem>(gas: u64, regs: &mut Regs, m: &mut M, c: &mut AccCtx) -> (HostStatus, u64) {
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
fn write_checked<Hs: Hasher>(x: &mut Implications, d: u32, k: &[u8], v: &[u8]) -> u64 {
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

/// $k \cdot n$ as a gas cost, or `None` if it exceeds $2^{64} - 1$ (then $\varrho < g$).
pub fn mul_gas(k: u64, n: u64) -> Option<u64> {
    if k != 0 && n > u64::MAX / k {
        None
    } else {
        Some(k * n)
    }
}

/// $\mathbf{v}[i]$, or 0 past its end (jam-lean's `getD i 0`).
pub fn get_or_zero(v: &[u32], i: u64) -> u32 {
    if i < v.len() as u64 {
        v[i as usize]
    } else {
        0
    }
}

/// Whether two always-accumulate maps hold the same entries.
pub fn maps_equal(a: &SortedMap<u32, u64>, b: &SortedMap<u32, u64>) -> bool {
    let (x, y) = (a.as_slice(), b.as_slice());
    let mut eq = x.len() == y.len();
    let mut i = 0;
    while eq && i < x.len() {
        if x[i].key != y[i].key || x[i].value != y[i].value {
            eq = false;
        }
        i += 1;
    }
    eq
}

/// $\Omega_B$'s assigners check: for each core $i < \mathsf{C}$, the entry is unchanged or $x_s$ holds it.
pub fn assigners_ok(fresh: &[u32], old: &[u32], cores: u64, id: u32) -> bool {
    let mut good = true;
    let mut i = 0;
    while good && i < cores {
        let o = get_or_zero(old, i);
        if get_or_zero(fresh, i) != o && id != o {
            good = false;
        }
        i += 1;
    }
    good
}

/// The new assigners: $\mathsf{C}$ little-endian `u32`s from `b`, each $2^{32} - 1$ keeping the old entry.
pub fn decode_assigners(b: &[u8], old: &[u32], cores: u64) -> Vec<u32> {
    let mut out: Vec<u32> = Vec::new();
    let mut i: u64 = 0;
    while i < cores {
        let x = decode_le(b, (4 * i) as usize, 4) as u32;
        if x == u32::MAX {
            out.push(get_or_zero(old, i));
        } else {
            out.push(x);
        }
        i += 1;
    }
    out
}

/// The new always-accumulate map: $n$ entries $(\mathcal{E}_4^{-1}, \mathcal{E}_8^{-1})$ of 12 octets each,
/// inserted in order (a repeated service keeps its last gas, as `ExtTreeMap.ofList`).
pub fn decode_always(b: &[u8], n: u64) -> SortedMap<u32, u64> {
    let mut z: SortedMap<u32, u64> = SortedMap::empty();
    let mut i: u64 = 0;
    while i < n {
        let s = decode_le(b, (12 * i) as usize, 4) as u32;
        let g = decode_le(b, (12 * i + 4) as usize, 8);
        z.insert(s, g);
        i += 1;
    }
    z
}

/// `bless`'s new assigners: kept for $2^{64} - 1$, else read at `aw`; `None` if unreadable.
pub fn bless_assigners<M: Mem>(m: &M, aw: u64, old: &[u32], cores: u64) -> Option<Vec<u32>> {
    if aw == u64::MAX {
        let mut v: Vec<u32> = Vec::new();
        v.extend_from_slice(old);
        Some(v)
    } else {
        match read_mem(m, aw, 4 * cores) {
            None => None,
            Some(b) => Some(decode_assigners(&b, old, cores)),
        }
    }
}

/// `bless`'s new always-accumulate map: kept for $2^{64} - 1$, else $n$ entries read at `ow`; `None`
/// if unreadable (including a length of $2^{64}$ or more).
pub fn bless_always<M: Mem>(m: &M, ow: u64, n: u64, old: &SortedMap<u32, u64>) -> Option<SortedMap<u32, u64>> {
    if ow == u64::MAX {
        Some(old.clone())
    } else {
        match mul_gas(12, n) {
            None => None,
            Some(len) => match read_mem(m, ow, len) {
                None => None,
                Some(b) => Some(decode_always(&b, n)),
            },
        }
    }
}

/// `bless`'s permission: the manager may set anything; another service only hands over the roles it
/// holds and changes nothing else.
pub fn bless_allowed(
    x: &Implications,
    cores: u64,
    m2: u64,
    v2: u64,
    r2: u64,
    assigners: &[u32],
    z: &SortedMap<u32, u64>,
) -> bool {
    let p = &x.state;
    if x.id == p.manager {
        return true;
    }
    if m2 != p.manager as u64 {
        return false;
    }
    if !assigners_ok(assigners, &p.assigners, cores, x.id) {
        return false;
    }
    if v2 != p.delegator as u64 && x.id != p.delegator {
        return false;
    }
    if r2 != p.registrar as u64 && x.id != p.registrar {
        return false;
    }
    maps_equal(z, &p.always_acc)
}

/// `bless`'s HUH test: not allowed, or $\mathbf{z}$ read from memory has fewer than $n$ distinct services.
pub fn bless_refused(
    x: &Implications,
    cores: u64,
    m2: u64,
    v2: u64,
    r2: u64,
    assigners: &[u32],
    z: &SortedMap<u32, u64>,
    ow: u64,
    n: u64,
) -> bool {
    if !bless_allowed(x, cores, m2, v2, r2, assigners, z) {
        return true;
    }
    if ow == u64::MAX {
        return false;
    }
    if z.len() as u64 != n {
        true
    } else {
        false
    }
}

/// `bless`'s WHO test: $m$, $v$ or $r$ is not a service id ($\ge 2^{32}$).
pub fn not_service_ids(m2: u64, v2: u64, r2: u64) -> bool {
    if m2 > u32::MAX as u64 {
        return true;
    }
    if v2 > u32::MAX as u64 {
        return true;
    }
    if r2 > u32::MAX as u64 {
        true
    } else {
        false
    }
}

/// $\Omega_B$, `bless` = 16: set the privileges $m = \varphi_7$, $\mathbf{a}$ (at $\varphi_8$), $v = \varphi_9$,
/// $r = \varphi_{10}$ and $\mathbf{z}$ ($\varphi_{12}$ entries at $\varphi_{11}$); each is kept for $2^{64} - 1$ and
/// each assigner entry for $2^{32} - 1$. HUH if not allowed ([`bless_allowed`]) or $\mathbf{z}$ has
/// repeated services; WHO if $m$, $v$ or $r$ is not a service id.
/// $g = \mathsf{M}_{B,c} + \varphi_{12} \cdot \mathsf{M}_{B,\ell}$.
///
/// Refines `JAM.AccHost.bless`.
pub fn host_bless<M: Mem>(gas: u64, regs: &mut Regs, m: &mut M, params: &Params, c: &mut AccCtx) -> (HostStatus, u64) {
    let (mw, aw, vw, rw, ow, n) = (regs[7], regs[8], regs[9], regs[10], regs[11], regs[12]);
    let cores = params.core_count as u64;
    match charge(gas, add_gas(422, mul_gas(20, n))) {
        None => (HostStatus::Oog, 0),
        Some(left) => {
            let assigners = match bless_assigners(m, aw, &c.x.state.assigners, cores) {
                None => return (HostStatus::Panic, left),
                Some(a) => a,
            };
            let z = match bless_always(m, ow, n, &c.x.state.always_acc) {
                None => return (HostStatus::Panic, left),
                Some(z) => z,
            };
            let m2 = if mw == u64::MAX { c.x.state.manager as u64 } else { mw };
            let v2 = if vw == u64::MAX { c.x.state.delegator as u64 } else { vw };
            let r2 = if rw == u64::MAX { c.x.state.registrar as u64 } else { rw };
            if bless_refused(&c.x, cores, m2, v2, r2, &assigners, &z, ow, n) {
                regs[7] = HUH;
                return (HostStatus::Cont, left);
            }
            if not_service_ids(m2, v2, r2) {
                regs[7] = WHO;
                return (HostStatus::Cont, left);
            }
            c.x.state.manager = m2 as u32;
            c.x.state.assigners = assigners;
            c.x.state.delegator = v2 as u32;
            c.x.state.registrar = r2 as u32;
            c.x.state.always_acc = z;
            regs[7] = OK;
            (HostStatus::Cont, left)
        }
    }
}

/// The 32-octet hashes of `b`, `q` of them.
pub fn chunks32(b: &[u8], q: u64) -> Vec<[u8; 32]> {
    let mut out: Vec<[u8; 32]> = Vec::new();
    let mut i: u64 = 0;
    while i < q {
        let mut h = [0u8; 32];
        let mut j = 0;
        while j < 32 {
            h[j] = b[(32 * i) as usize + j];
            j += 1;
        }
        out.push(h);
        i += 1;
    }
    out
}

/// $\Omega_A$, `assign` = 17: core $\varphi_7$'s authorizer queue becomes the $\mathsf{Q}$ hashes at $\varphi_8$ and
/// its assigner $\varphi_9$. CORE if $\varphi_7 \ge \mathsf{C}$; HUH unless $x_s$ is the core's assigner; WHO if
/// $\varphi_9$ is not a service id. As jam-lean's `List.set`, an entry past the end is left alone.
///
/// Refines `JAM.AccHost.assign`.
pub fn host_assign<M: Mem>(gas: u64, regs: &mut Regs, m: &mut M, params: &Params, c: &mut AccCtx) -> (HostStatus, u64) {
    let (k, o, a) = (regs[7], regs[8], regs[9]);
    let q = params.auth_queue_size as u64;
    match charge(gas, Some(1818)) {
        None => (HostStatus::Oog, 0),
        Some(left) => match read_mem(m, o, 32 * q) {
            None => (HostStatus::Panic, left),
            Some(b) => {
                if k >= params.core_count as u64 {
                    regs[7] = CORE;
                } else if c.x.id != get_or_zero(&c.x.state.assigners, k) {
                    regs[7] = HUH;
                } else if a > u32::MAX as u64 {
                    regs[7] = WHO;
                } else {
                    let hs = chunks32(&b, q);
                    if k < c.x.state.auth_queue.len() as u64 {
                        c.x.state.auth_queue[k as usize] = hs;
                    }
                    if k < c.x.state.assigners.len() as u64 {
                        c.x.state.assigners[k as usize] = a as u32;
                    }
                    regs[7] = OK;
                }
                (HostStatus::Cont, left)
            }
        },
    }
}

/// $z \in \mathbb{V}$: $z = 3c$ with $2 \le c \le \mathsf{C}$ (GP eq. `valcount`).
pub fn valid_key_count(cores: u64, z: u64) -> bool {
    z % 3 == 0 && 2 <= z / 3 && z / 3 <= cores
}

/// The 336-octet validator keys of `b`, `z` of them.
pub fn chunks336(b: &[u8], z: u64) -> Vec<[u8; 336]> {
    let mut out: Vec<[u8; 336]> = Vec::new();
    let mut i: u64 = 0;
    while i < z {
        let mut k = [0u8; 336];
        let mut j = 0;
        while j < 336 {
            k[j] = b[(336 * i) as usize + j];
            j += 1;
        }
        out.push(k);
        i += 1;
    }
    out
}

/// $\Omega_D$, `designate` = 18: the staging keys become the $\varphi_8$ keys of 336 octets at $\varphi_7$. HUH
/// unless $\varphi_8 \in \mathbb{V}$ and $x_s$ is the delegator. $g = \mathsf{M}_{D,c} + \varphi_8 \cdot \mathsf{M}_{D,\ell}$.
///
/// Refines `JAM.AccHost.designate`.
pub fn host_designate<M: Mem>(gas: u64, regs: &mut Regs, m: &mut M, params: &Params, c: &mut AccCtx) -> (HostStatus, u64) {
    let (o, z) = (regs[7], regs[8]);
    match charge(gas, add_gas(1100, mul_gas(302, z))) {
        None => (HostStatus::Oog, 0),
        Some(left) => {
            // a length of 2^64 or more is not readable
            let len = match mul_gas(336, z) {
                None => return (HostStatus::Panic, left),
                Some(l) => l,
            };
            match read_mem(m, o, len) {
                None => (HostStatus::Panic, left),
                Some(v) => {
                    if !valid_key_count(params.core_count as u64, z) || c.x.id != c.x.state.delegator {
                        regs[7] = HUH;
                    } else {
                        c.x.state.staging = chunks336(&v, z);
                        regs[7] = OK;
                    }
                    (HostStatus::Cont, left)
                }
            }
        }
    }
}

/// The 32 octets of `b` from 0 as an array (`b` has at least 32).
fn hash32(b: &[u8]) -> [u8; 32] {
    let mut h = [0u8; 32];
    let mut j = 0;
    while j < 32 {
        h[j] = b[j];
        j += 1;
    }
    h
}

/// $\Omega_U$, `upgrade` = 21: service $d = \varphi_7$ ($x_s$ for $2^{64} - 1$) gets the code hash at
/// $\varphi_8$ and the gas limits $\varphi_9$, $\varphi_{10}$. WHO if $d$ is not a service; HUH unless
/// $x_s \in \{d, E(\mathbf{d}, d)\}$; otherwise $d$ joins $x_\mathbf{w}$. $g = 1028$.
///
/// Refines `JAM.AccHost.upgrade`.
pub fn host_upgrade<M: Mem>(gas: u64, regs: &mut Regs, m: &mut M, c: &mut AccCtx) -> (HostStatus, u64) {
    let (o, g, mg) = (regs[8], regs[9], regs[10]);
    match charge(gas, Some(1028)) {
        None => (HostStatus::Oog, 0),
        Some(left) => match read_mem(m, o, 32) {
            None => (HostStatus::Panic, left),
            Some(h) => {
                let d = tgt(regs[7], c.x.id);
                regs[7] = if d > u32::MAX as u64 { WHO } else { upgrade_checked(&mut c.x, d as u32, hash32(&h), g, mg) };
                (HostStatus::Cont, left)
            }
        },
    }
}

/// `upgrade`'s checks and update on $x$ for a service id $d$.
fn upgrade_checked(x: &mut Implications, d: u32, h: [u8; 32], g: u64, mg: u64) -> u64 {
    if !x.state.accounts.contains(&d) {
        return WHO;
    }
    if !may_modify(x, d) {
        return HUH;
    }
    match x.state.accounts.get_mut(&d) {
        Some(a) => {
            a.code_hash = h;
            a.min_acc_gas = g;
            a.min_memo_gas = mg;
        }
        None => return WHO,
    }
    x.modified.insert(d);
    OK
}

/// $\Omega_V$, `supervisor` = 29: service $d = \varphi_7$'s supervisor becomes $u = \varphi_8$ (each
/// $x_s$ for $2^{64} - 1$), recorded with $u$'s creation slot. WHO unless both are services; HUH
/// unless $x_s = E(\mathbf{d}, d)$; otherwise $d$ joins $x_\mathbf{w}$. $g = 1000$.
///
/// Refines `JAM.AccHost.supervisor`.
pub fn host_supervisor(gas: u64, regs: &mut Regs, c: &mut AccCtx) -> (HostStatus, u64) {
    match charge(gas, Some(1000)) {
        None => (HostStatus::Oog, 0),
        Some(left) => {
            let d = tgt(regs[7], c.x.id);
            let u = tgt(regs[8], c.x.id);
            regs[7] = if d > u32::MAX as u64 || u > u32::MAX as u64 {
                WHO
            } else {
                supervisor_checked(&mut c.x, d as u32, u as u32)
            };
            (HostStatus::Cont, left)
        }
    }
}

/// `supervisor`'s checks and update on $x$ for service ids $d$, $u$.
fn supervisor_checked(x: &mut Implications, d: u32, u: u32) -> u64 {
    if !x.state.accounts.contains(&d) {
        return WHO;
    }
    let uc = match x.state.accounts.get(&u) {
        None => return WHO,
        Some(ua) => ua.created,
    };
    if x.id != effective_supervisor(&x.state.accounts, d) {
        return HUH;
    }
    match x.state.accounts.get_mut(&d) {
        Some(a) => {
            a.supervisor = u;
            a.supervisor_created = uc;
        }
        None => return WHO,
    }
    x.modified.insert(d);
    OK
}
