//! The accumulate host functions on the context $(x, y)$ (GP v0.8.1 Appendix B,
//! `sec:accumulatefunctions`; jam-lean's `JAM/Accumulate.lean`, namespace `JAM.AccHost`):
//! `write`, `checkpoint`, `yield`, and the privileged `bless`, `assign` and `designate`. The common rules are as for the general functions: charge $g$
//! first; with $\varrho < g$ the result is $\infty$ with all gas consumed and nothing else changed.
//!
//! Proved equal to jam-lean in `lean/Refines/JamAccumulate/Accumulate.lean`.

use jam_account::{effective_supervisor, threshold, Accounts, ServiceAccount, REQUEST_LEN_BOUND};
use jam_hash::Blake2b256;
use jam_pvm::mem::Mem;
use jam_pvm::program::Regs;
use jam_pvm::psi_h::HostStatus;

use super::general::{add_gas, charge, mem_gas, read_mem, CASH, CORE, FULL, HUH, LOW, NONE, OK, WHO};
use crate::ctx::{AccCtx, Implications, Provision};
use jam_codec::decode_le;
use jam_collections::SortedMap;
use jam_work::{DeferredTransfer, Params};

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

/// $\mathsf{S}$, the least public service id.
const MIN_PUBLIC: u64 = 65536;

/// $\text{check}(i)$ (GP eq. `newserviceindex`): from $i$, step to the next candidate while it names an
/// account, at most `fuel` times.
///
/// Refines `JAM.checkId d fuel i`.
pub fn check_id(d: &Accounts, fuel: u64, i: u64) -> u64 {
    let mut i = i;
    let mut k = fuel;
    while k > 0 {
        if id_taken(d, i) {
            i = (i.saturating_sub(MIN_PUBLIC) + 1) % ((1u64 << 32) - (1u64 << 8) - MIN_PUBLIC) + MIN_PUBLIC;
            k -= 1;
        } else {
            k = 0;
        }
    }
    i
}

/// Whether `i` names an account of `d`.
fn id_taken(d: &Accounts, i: u64) -> bool {
    if i > u32::MAX as u64 {
        return false;
    }
    d.contains(&(i as u32))
}

/// Mode $x \in \{0, 2\}$: paid from the balance (else from the supervisor balance).
fn mode_from_bal(mode: u64) -> bool {
    if mode == 0 {
        return true;
    }
    mode == 2
}

/// Mode $x \in \{0, 1\}$: the new account's threshold lands in its balance (else its supervisor balance).
fn mode_to_bal(mode: u64) -> bool {
    if mode == 0 {
        return true;
    }
    mode == 1
}

/// $x_s$'s creation slot, or 0 when $x_s$ is not an account (jam-lean's default account).
fn self_created(x: &Implications) -> u32 {
    match x.state.accounts.get(&x.id) {
        Some(a) => a.created,
        None => 0,
    }
}

/// `new`'s permission: from $s$'s balance ($x \in \{0, 2\}$) $x_s$ may modify $s$; from its supervisor
/// balance, $x_s = E(\mathbf{d}, s)$.
fn new_allowed(x: &Implications, s: u32, from_bal: bool) -> bool {
    if from_bal {
        may_modify(x, s)
    } else {
        x.id == effective_supervisor(&x.state.accounts, s)
    }
}

/// `new`'s HUH test: a mode above 3, no permission, or a gratis offset from a non-manager.
fn new_refused(x: &Implications, s: u32, mode: u64, f: u64) -> bool {
    if mode > 3 {
        return true;
    }
    if !new_allowed(x, s, mode_from_bal(mode)) {
        return true;
    }
    if f == 0 {
        return false;
    }
    x.id != x.state.manager
}

/// $\Omega_N$, `new` = 20: service $s = \varphi_7$ ($x_s$ for $2^{64} - 1$) funds a new account from the
/// 60 octets at $\varphi_{10}$ (code hash $c$, request length $l$, gas limits $g$, $m$, gratis offset
/// $f$), with desired id $\varphi_8$ and mode $\varphi_9$. HUH if $l \ge 2^{32} - 2$; WHO if $s$ is not a
/// service; HUH for a bad mode, no permission, or $f \ne 0$ from a non-manager; CASH if $s$ cannot pay
/// $a_t$; FULL if the registrar's chosen id is taken; otherwise $\varphi'_7$ is the new id. $g = 3855$.
///
/// Refines `JAM.AccHost.new` at the timeslot `slot` ($\mathbf{H}_T$).
pub fn host_new<Hs: Blake2b256, M: Mem>(gas: u64, regs: &mut Regs, m: &mut M, slot: u32, c: &mut AccCtx) -> (HostStatus, u64) {
    let (i, mode, o) = (regs[8], regs[9], regs[10]);
    match charge(gas, Some(3855)) {
        None => (HostStatus::Oog, 0),
        Some(left) => match read_mem(m, o, 60) {
            None => (HostStatus::Panic, left),
            Some(e) => {
                let s = tgt(regs[7], c.x.id);
                regs[7] = new_checked::<Hs>(&mut c.x, s, i, mode, &e, slot);
                (HostStatus::Cont, left)
            }
        },
    }
}

/// `new`'s payment: the payer's balance and supervisor balance after paying $a_t$ from one of them,
/// or `None` (CASH) if that one is short or the two fall below the payer's own $a_t$ (`u128`).
fn new_pay(sb: u64, ssb: u64, smin: u128, t: u64, from_bal: bool) -> Option<(u64, u64)> {
    let (bal, sbal) = if from_bal {
        if sb < t {
            return None;
        }
        (sb - t, ssb)
    } else {
        if ssb < t {
            return None;
        }
        (sb, ssb - t)
    };
    if (bal as u128 + sbal as u128) < smin {
        return None;
    }
    Some((bal, sbal))
}

/// The registrar choosing a protected id $i < \mathsf{S}$.
fn new_reg_pick(x: &Implications, i: u64) -> bool {
    if x.id == x.state.registrar {
        i < MIN_PUBLIC
    } else {
        false
    }
}

/// `new`'s FULL test: the registrar's chosen id is taken.
fn new_full(x: &Implications, i: u64, reg_pick: bool) -> bool {
    if reg_pick {
        id_taken(&x.state.accounts, i)
    } else {
        false
    }
}

/// `new`'s id $i'$ and next free id $i^*$.
fn new_ids(x: &Implications, i: u64, reg_pick: bool) -> (u32, u32) {
    if reg_pick {
        (i as u32, x.next_free)
    } else {
        let start = MIN_PUBLIC
            + ((x.next_free as u64).saturating_sub(MIN_PUBLIC) + 42) % ((1u64 << 32) - MIN_PUBLIC - (1u64 << 8));
        let n = x.state.accounts.len() as u64 + 1;
        (x.next_free, check_id(&x.state.accounts, n, start) as u32)
    }
}

/// `new` on $x$ once the 60 octets `e` are read.
fn new_checked<Hs: Blake2b256>(x: &mut Implications, s: u64, i: u64, mode: u64, e: &[u8], slot: u32) -> u64 {
    let ch = hash32(e);
    let l = decode_le(e, 32, 4);
    let g = decode_le(e, 36, 8);
    let mg = decode_le(e, 44, 8);
    let f = decode_le(e, 52, 8);
    if l >= REQUEST_LEN_BOUND {
        return HUH;
    }
    if s > u32::MAX as u64 {
        return WHO;
    }
    let s = s as u32;
    let mut sa = match x.state.accounts.get(&s) {
        None => return WHO,
        Some(sa) => sa.clone(),
    };
    let (sb, ssb, smin) = (sa.balance, sa.supervisor_balance, sa.min_balance());
    if new_refused(x, s, mode, f) {
        return HUH;
    }
    // the new account: l[c, l] = [] on an empty account, so a_i = 2, a_o = 81 + l
    let mut a = ServiceAccount {
        entries: SortedMap::empty(),
        preimages: SortedMap::empty(),
        items: 0,
        octets: 0,
        gratis: f,
        code_hash: ch,
        balance: 0,
        supervisor: x.id,
        supervisor_created: self_created(x),
        supervisor_balance: 0,
        min_acc_gas: g,
        min_memo_gas: mg,
        created: slot,
        last_acc: 0,
        parent: x.id,
    };
    a.request_set::<Hs>(&ch, l as u32, &[]);
    let t = a.min_balance(); // at most 100 + 20 + 81 + 2^32, so it fits u64
    let t = t as u64;
    if mode_to_bal(mode) {
        a.balance = t;
    } else {
        a.supervisor_balance = t;
    }
    let (bal, sbal) = match new_pay(sb, ssb, smin, t, mode_from_bal(mode)) {
        None => return CASH,
        Some(p) => p,
    };
    let reg_pick = new_reg_pick(x, i);
    if new_full(x, i, reg_pick) {
        return FULL;
    }
    let (id, next) = new_ids(x, i, reg_pick);
    // as jam-lean: insert the new account, then s's updated account (which wins if they coincide)
    sa.balance = bal;
    sa.supervisor_balance = sbal;
    x.state.accounts.insert(id, a);
    x.state.accounts.insert(s, sa);
    x.next_free = next;
    x.modified.insert(s);
    id as u64
}

/// `eject`'s HUH test: $d = x_s$, $x_s \ne E(\mathbf{d}, d)$, $d$ created in this slot, or $d$ still
/// holding items.
fn eject_refused(x: &Implications, d: u32, created: u32, items: u32, slot: u32) -> bool {
    if d == x.id {
        return true;
    }
    if x.id != effective_supervisor(&x.state.accounts, d) {
        return true;
    }
    if created == slot {
        return true;
    }
    items != 0
}

/// $\Omega_J$, `eject` = 23: remove service $d = \varphi_7$ and credit its balance and supervisor balance
/// to $x_s$. WHO if $d$ is not a service; HUH if $d = x_s$, $x_s \ne E(\mathbf{d}, d)$, $d$ was created
/// in this slot (`slot`, $\mathbf{H}_T$) or still has items; otherwise $d$ and $x_s$ join $x_\mathbf{w}$.
/// $g = 458$.
///
/// The credit cannot exceed $2^{64}$ while the total balance is below $2^{64}$ (`BalanceBound`,
/// Adam's D2); the addition saturates, so the Rust never panics. $x_s$ is always an account in
/// $\Psi_A$ (`SelfInv`); without one the result is HUH, a path jam-lean reaches only from a context
/// $\Psi_A$ never builds.
///
/// Refines `JAM.AccHost.eject`.
pub fn host_eject(gas: u64, regs: &mut Regs, slot: u32, c: &mut AccCtx) -> (HostStatus, u64) {
    match charge(gas, Some(458)) {
        None => (HostStatus::Oog, 0),
        Some(left) => {
            let d = regs[7];
            regs[7] = if d > u32::MAX as u64 { WHO } else { eject_checked(&mut c.x, d as u32, slot) };
            (HostStatus::Cont, left)
        }
    }
}

/// `eject`'s checks and update on $x$ for a service id $d$.
fn eject_checked(x: &mut Implications, d: u32, slot: u32) -> u64 {
    let (db, dsb, dc, di) = match x.state.accounts.get(&d) {
        None => return WHO,
        Some(da) => (da.balance, da.supervisor_balance, da.created, da.items),
    };
    if eject_refused(x, d, dc, di, slot) {
        return HUH;
    }
    let mut me = match x.state.accounts.get(&x.id) {
        None => return HUH,
        Some(a) => a.clone(),
    };
    me.balance = me.balance.saturating_add(db).saturating_add(dsb);
    x.state.accounts.remove(&d);
    x.state.accounts.insert(x.id, me);
    x.modified.insert(d);
    x.modified.insert(x.id);
    OK
}

// ---------------------------------------------------------------------------------------------
// transfer, query, solicit, forget, provide (accumulation PR6)
// ---------------------------------------------------------------------------------------------

/// Debits the balance ($x \in \{0, 2\}$) or the supervisor balance ($x \in \{1, 3\}$).
fn debits_balance(mode: u64) -> bool {
    mode == 0 || mode == 2
}

/// Credits the supervisor balance ($x \in \{2, 3\}$) rather than the balance ($x \in \{0, 1\}$).
fn credits_supervisor(mode: u64) -> bool {
    mode == 2 || mode == 3
}

/// $p_s$ of $\Omega_T$: $x_s \in \{s, E(\mathbf{d}, s)\}$ for $x \in \{0, 2\}$, $x_s = E(\mathbf{d}, s)$
/// otherwise.
///
/// Refines `JAM.AccHost.transferPs`.
fn transfer_ps(x: &Implications, src: u32, mode: u64) -> bool {
    if debits_balance(mode) {
        may_modify(x, src)
    } else {
        x.id == effective_supervisor(&x.state.accounts, src)
    }
}

/// $p_d$ of $\Omega_T$: $o \neq 0$, or $x_s \in \{d, E(\mathbf{d}, d)\}$ and ($x \in \{1, 2\}$ or $s \neq d$).
///
/// Refines `JAM.AccHost.transferPd`.
fn transfer_pd(x: &Implications, src: u32, dst: u32, mode: u64, o: u64) -> bool {
    o != 0 || (may_modify(x, dst) && (mode == 1 || mode == 2 || src != dst))
}

/// CASH for the source's balances $(b, b')$ and threshold $a_t$: the debit exceeds the debited balance,
/// or $b + b' < a_t$ after the debit and, when $s = d$ with $o = 0$ (`credit_self`), the credit.
fn transfer_cash(sb: u64, ssb: u64, smin: u128, mode: u64, amount: u64, credit_self: bool) -> bool {
    let (b, s) = if debits_balance(mode) {
        if amount > sb {
            return true;
        }
        (sb - amount, ssb)
    } else {
        if amount > ssb {
            return true;
        }
        (sb, ssb - amount)
    };
    let (b, s) = if credit_self {
        if credits_supervisor(mode) {
            (b, s.saturating_add(amount))
        } else {
            (b.saturating_add(amount), s)
        }
    } else {
        (b, s)
    };
    (b as u128) + (s as u128) < smin
}

/// $\Omega_T$'s checks, without changing anything: WHO, HUH, LOW, CASH, or OK when the transfer
/// commits. CASH is computed on the source's balances after the debit and, for $o = 0$ and $s = d$,
/// the credit, exactly as jam-lean's `transferCode` reads $\mathbf{d}'[s]$.
fn transfer_check(x: &Implications, src: u64, dst: u64, mode: u64, amount: u64, l: u64, o: u64) -> u64 {
    if src > u32::MAX as u64 || dst > u32::MAX as u64 {
        return WHO;
    }
    let (src, dst) = (src as u32, dst as u32);
    let (sb, ssb, smin) = match x.state.accounts.get(&src) {
        None => return WHO,
        Some(sa) => (sa.balance, sa.supervisor_balance, sa.min_balance()),
    };
    let dmemo = match x.state.accounts.get(&dst) {
        None => return WHO,
        Some(da) => da.min_memo_gas,
    };
    if mode > 3 || !transfer_ps(x, src, mode) || !transfer_pd(x, src, dst, mode, o) {
        return HUH;
    }
    let low = o != 0 && l < dmemo;
    if low {
        return LOW;
    }
    let credit_self = o == 0 && src == dst;
    if transfer_cash(sb, ssb, smin, mode, amount, credit_self) {
        return CASH;
    }
    OK
}

/// $\Omega_T$'s commit once `transfer_check` gave OK: the debit of $s$, then for $o = 0$ the credit
/// of $d$ (each through `get_mut`), the modified services, and for $o \neq 0$ the deferred transfer.
/// The credit saturates; it cannot exceed $2^{64}$ while the total balance is below $2^{64}$
/// (`BalanceBound`, Adam's D2).
fn transfer_commit(x: &mut Implications, src: u32, dst: u32, mode: u64, amount: u64, l: u64, o: u64, memo: Vec<u8>) {
    if let Some(sa) = x.state.accounts.get_mut(&src) {
        debit(sa, mode, amount);
    }
    if o == 0 {
        if let Some(da) = x.state.accounts.get_mut(&dst) {
            credit(da, mode, amount);
        }
        x.modified.insert(src);
        x.modified.insert(dst);
    } else {
        x.xfers.push(DeferredTransfer {
            source: src,
            dest: dst,
            dest_supervisor: credits_supervisor(mode),
            amount,
            memo,
            gas: l,
        });
        x.modified.insert(src);
    }
}

/// The debit of $\Omega_T$, after CASH has checked that the debited balance covers the amount.
fn debit(a: &mut ServiceAccount, mode: u64, amount: u64) {
    if debits_balance(mode) {
        a.balance = a.balance - amount;
    } else {
        a.supervisor_balance = a.supervisor_balance - amount;
    }
}

/// The immediate credit of $\Omega_T$ ($o = 0$). It saturates, which never happens while the total
/// balance is below $2^{64}$ (`BalanceBound`).
fn credit(a: &mut ServiceAccount, mode: u64, amount: u64) {
    if credits_supervisor(mode) {
        a.supervisor_balance = a.supervisor_balance.saturating_add(amount);
    } else {
        a.balance = a.balance.saturating_add(amount);
    }
}

/// $\Omega_T$, `transfer` = 22: from source $s = \varphi_7$ to destination $d = \varphi_8$ (each $x_s$
/// for $2^{64} - 1$), mode $x = \varphi_9$, amount $\varphi_{10}$, gas limit $l = \varphi_{11}$, memo at
/// $o = \varphi_{12}$ ($\mathsf{W}_T$ octets; none for $o = 0$, which credits $d$ at once).
/// $g = \mathsf{M}_T + t$ with $t = l$ for a deferred transfer that succeeds and 0 otherwise, so the
/// memo is read and the checks run before the charge; they change nothing.
///
/// Refines `JAM.AccHost.transfer`.
pub fn host_transfer<M: Mem>(gas: u64, regs: &mut Regs, m: &mut M, params: &Params, c: &mut AccCtx) -> (HostStatus, u64) {
    let (mode, amount, l, o) = (regs[9], regs[10], regs[11], regs[12]);
    let src = tgt(regs[7], c.x.id);
    let dst = tgt(regs[8], c.x.id);
    let memo = if o == 0 { Some(Vec::new()) } else { read_mem(m, o, params.memo_size as u64) };
    match memo {
        None => match charge(gas, Some(575)) {
            None => (HostStatus::Oog, 0),
            Some(left) => (HostStatus::Panic, left),
        },
        Some(memo) => {
            let r = transfer_check(&c.x, src, dst, mode, amount, l, o);
            let t = if r == OK && o != 0 { l } else { 0 };
            match charge(gas, add_gas(575, Some(t))) {
                None => (HostStatus::Oog, 0),
                Some(left) => {
                    if r == OK {
                        transfer_commit(&mut c.x, src as u32, dst as u32, mode, amount, l, o, memo);
                    }
                    regs[7] = r;
                    (HostStatus::Cont, left)
                }
            }
        }
    }
}

/// $\Omega_Q$, `query` = 24: the request $(h, z)$ of service $\varphi_7$ ($x_s$ for $2^{64} - 1$), $h$
/// at $\varphi_8$, $z = \varphi_9$. HUH if $z \notin \preimagelen$; WHO if $\varphi_7$ names no service;
/// otherwise $(\varphi'_7, \varphi'_8)$ encodes the history (NONE, 0 if none). $g = 643$.
///
/// $x_s$ is read as $\mathbf{d}[x_s]$, which is always present in $\Psi_A$ (`SelfInv`); without it the
/// result is WHO, where jam-lean reads its default account.
///
/// Refines `JAM.AccHost.query`.
pub fn host_query<Hs: Blake2b256, M: Mem>(gas: u64, regs: &mut Regs, m: &mut M, c: &mut AccCtx) -> (HostStatus, u64) {
    let (o, z) = (regs[8], regs[9]);
    match charge(gas, Some(643)) {
        None => (HostStatus::Oog, 0),
        Some(left) => {
            if z >= REQUEST_LEN_BOUND {
                regs[7] = HUH;
                return (HostStatus::Cont, left);
            }
            let h = match read_mem(m, o, 32) {
                None => return (HostStatus::Panic, left),
                Some(h) => hash32(&h),
            };
            let d = tgt(regs[7], c.x.id);
            let (r7, r8) = if d > u32::MAX as u64 { (WHO, regs[8]) } else { query_lookup::<Hs>(&c.x.state.accounts, d as u32, &h, z, regs[8]) };
            regs[7] = r7;
            regs[8] = r8;
            (HostStatus::Cont, left)
        }
    }
}

/// $(\varphi'_7, \varphi'_8)$ of $\Omega_Q$ for service $d$: WHO (with $\varphi_8$ kept) if $d$ is not a
/// service, otherwise as [`query_regs`].
fn query_lookup<Hs: Blake2b256>(accts: &Accounts, d: u32, h: &[u8; 32], z: u64, r8: u64) -> (u64, u64) {
    match accts.get(&d) {
        None => (WHO, r8),
        Some(a) => query_regs(a.request_get::<Hs>(h, z)),
    }
}

/// $(\varphi'_7, \varphi'_8)$ of $\Omega_Q$ for a request history: NONE, 0 if none (or longer than 3);
/// $(0, 0)$, $(1 + 2^{32} x, 0)$, $(2 + 2^{32} x, y)$ or $(3 + 2^{32} x, y + 2^{32} z)$.
fn query_regs(t: Option<Vec<u32>>) -> (u64, u64) {
    match t {
        None => (NONE, 0),
        Some(t) => {
            let n = t.len();
            if n == 0 {
                (0, 0)
            } else if n == 1 {
                (1 + ((t[0] as u64) << 32), 0)
            } else if n == 2 {
                (2 + ((t[0] as u64) << 32), t[1] as u64)
            } else if n == 3 {
                (3 + ((t[0] as u64) << 32), t[1] as u64 + ((t[2] as u64) << 32))
            } else {
                (NONE, 0)
            }
        }
    }
}

/// $[a, b]$.
fn pair(a: u32, b: u32) -> Vec<u32> {
    let mut v = Vec::new();
    v.push(a);
    v.push(b);
    v
}

/// $[a, b, c]$.
fn triple(a: u32, b: u32, c: u32) -> Vec<u32> {
    let mut v = pair(a, b);
    v.push(c);
    v
}

/// The history a solicit sets: $[]$ for a new request, $[p, q, t]$ after $[p, q]$; `None` (HUH) otherwise.
fn solicit_history(t: Option<Vec<u32>>, slot: u32) -> Option<Vec<u32>> {
    match t {
        None => Some(Vec::new()),
        Some(t) => {
            if t.len() == 2 {
                Some(triple(t[0], t[1], slot))
            } else {
                None
            }
        }
    }
}

/// $\Omega_S$, `solicit` = 25: solicit $(h, z)$ for service $d = \varphi_7$ ($x_s$ for $2^{64} - 1$), $h$
/// at $\varphi_8$, $z = \varphi_9$. HUH if $z \notin \preimagelen$; WHO if $d$ is not a service; HUH if
/// the request cannot be (re-)solicited, then HUH unless $x_s \in \{d, E(\mathbf{d}, d)\}$; FULL if the
/// footprint would not fit or $a_t > a_b + a_{b'}$; otherwise OK and $d$ joins $x_\mathbf{w}$.
/// $g = 2193$.
///
/// Refines `JAM.AccHost.solicit`.
pub fn host_solicit<Hs: Blake2b256, M: Mem>(gas: u64, regs: &mut Regs, m: &mut M, slot: u32, c: &mut AccCtx) -> (HostStatus, u64) {
    let (o, z) = (regs[8], regs[9]);
    match charge(gas, Some(2193)) {
        None => (HostStatus::Oog, 0),
        Some(left) => {
            if z >= REQUEST_LEN_BOUND {
                regs[7] = HUH;
                return (HostStatus::Cont, left);
            }
            let h = match read_mem(m, o, 32) {
                None => return (HostStatus::Panic, left),
                Some(h) => hash32(&h),
            };
            let d = tgt(regs[7], c.x.id);
            regs[7] = if d > u32::MAX as u64 { WHO } else { solicit_checked::<Hs>(&mut c.x, d as u32, &h, z as u32, slot) };
            (HostStatus::Cont, left)
        }
    }
}

/// `solicit`'s checks and commit on $x$ for a service id $d$.
fn solicit_checked<Hs: Blake2b256>(x: &mut Implications, d: u32, h: &[u8; 32], z: u32, slot: u32) -> u64 {
    let (t, key, counts, gratis, funds) = match x.state.accounts.get(&d) {
        None => return WHO,
        Some(a) => {
            let t = solicit_history(a.request_get::<Hs>(h, z as u64), slot);
            let (key, counts) = a.request_set_counts::<Hs>(h, z);
            (t, key, counts, a.gratis, a.balance as u128 + a.supervisor_balance as u128)
        }
    };
    let t = match t {
        None => return HUH,
        Some(t) => t,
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
        Some(a) => a.request_commit(key, &t, items, octets),
        None => return WHO,
    }
    x.modified.insert(d);
    OK
}

/// $y < t - \mathsf{D}$ in $\mathbb{Z}$: the request's history entry $y$ is older than the expunge period.
fn expired(y: u32, slot: u32, d: u32) -> bool {
    (y as i64) < (slot as i64) - (d as i64)
}

/// What `forget` does to a request history: 0 erase the request, 1 erase it and drop the preimage,
/// 2 set the history `t`, 3 refuse (HUH).
fn forget_action(t: Option<Vec<u32>>, slot: u32, d: u32) -> (u8, Vec<u32>) {
    match t {
        None => (3, Vec::new()),
        Some(t) => {
            let n = t.len();
            if n == 0 {
                (0, Vec::new())
            } else if n == 1 {
                (2, pair(t[0], slot))
            } else if n == 2 {
                if expired(t[1], slot, d) {
                    (1, Vec::new())
                } else {
                    (3, Vec::new())
                }
            } else if n == 3 {
                if expired(t[1], slot, d) {
                    (2, pair(t[2], slot))
                } else {
                    (3, Vec::new())
                }
            } else {
                (3, Vec::new())
            }
        }
    }
}

/// $\Omega_F$, `forget` = 26: forget $(h, z)$ for service $d = \varphi_7$ ($x_s$ for $2^{64} - 1$), $h$
/// at $\varphi_8$, $z = \varphi_9$. HUH if $z \notin \preimagelen$; WHO if $d$ is not a service; HUH if
/// the request cannot be forgotten now, then HUH unless $x_s \in \{d, E(\mathbf{d}, d)\}$; otherwise OK
/// and $d$ joins $x_\mathbf{w}$. $g = 3250$.
///
/// Refines `JAM.AccHost.forget`.
pub fn host_forget<Hs: Blake2b256, M: Mem>(
    gas: u64,
    regs: &mut Regs,
    m: &mut M,
    slot: u32,
    params: &Params,
    c: &mut AccCtx,
) -> (HostStatus, u64) {
    let (o, z) = (regs[8], regs[9]);
    match charge(gas, Some(3250)) {
        None => (HostStatus::Oog, 0),
        Some(left) => {
            if z >= REQUEST_LEN_BOUND {
                regs[7] = HUH;
                return (HostStatus::Cont, left);
            }
            let h = match read_mem(m, o, 32) {
                None => return (HostStatus::Panic, left),
                Some(h) => hash32(&h),
            };
            let d = tgt(regs[7], c.x.id);
            regs[7] = if d > u32::MAX as u64 {
                WHO
            } else {
                forget_checked::<Hs>(&mut c.x, d as u32, &h, z as u32, slot, params.expunge_period)
            };
            (HostStatus::Cont, left)
        }
    }
}

/// `forget`'s checks and commit on $x$ for a service id $d$.
fn forget_checked<Hs: Blake2b256>(x: &mut Implications, d: u32, h: &[u8; 32], z: u32, slot: u32, period: u32) -> u64 {
    let (act, t) = match x.state.accounts.get(&d) {
        None => return WHO,
        Some(a) => forget_action(a.request_get::<Hs>(h, z as u64), slot, period),
    };
    if act == 3 {
        return HUH;
    }
    if !may_modify(x, d) {
        return HUH;
    }
    match x.state.accounts.get_mut(&d) {
        Some(a) => {
            if act == 2 {
                a.request_set::<Hs>(h, z, &t);
            } else {
                a.request_erase::<Hs>(h, z);
                if act == 1 {
                    a.preimages.remove(h);
                }
            }
        }
        None => return WHO,
    }
    x.modified.insert(d);
    OK
}

/// $(s, \mathbf{i}) < (s', \mathbf{i}')$: by service, then lexicographically by blob (jam-lean's order on
/// $\mathbb{N}_S \times \mathbb{B}$).
pub fn prov_lt(s: u32, b: &[u8], s2: u32, b2: &[u8]) -> bool {
    if s != s2 {
        return s < s2;
    }
    let n = if b.len() < b2.len() { b.len() } else { b2.len() };
    let mut i = 0;
    while i < n {
        if b[i] != b2[i] {
            return b[i] < b2[i];
        }
        i += 1;
    }
    b.len() < b2.len()
}

/// The position of $(s, \mathbf{i})$ in the strictly ascending provisions: whether it is present, and
/// the index of the first element not below it.
pub fn prov_find(p: &[Provision], s: u32, b: &[u8]) -> (bool, usize) {
    let mut i = 0;
    while i < p.len() {
        if !prov_lt(p[i].service, &p[i].blob, s, b) {
            let found = !prov_lt(s, b, p[i].service, &p[i].blob);
            return (found, i);
        }
        i += 1;
    }
    (false, p.len())
}

/// $\Omega_{\text{♈}}$, `provide` = 28: provide the $z = \varphi_9$ octets at $\varphi_8$ to service
/// $s = \varphi_7$ ($x_s$ for $2^{64} - 1$). HUH if $z \notin \preimagelen$; WHO if $s$ is not a service;
/// HUH unless $\mathbf{l}[\mathcal{H}(\mathbf{i}), z] = []$, or if $(s, \mathbf{i})$ is already provided;
/// otherwise OK and $(s, \mathbf{i})$ joins $x_\mathbf{p}$.
/// $g = \mathsf{M}_{\text{♈},c} + \mathcal{G}(\mathsf{M}_{\text{♈},\ell}, z)$.
///
/// Refines `JAM.AccHost.provide`.
pub fn host_provide<Hs: Blake2b256, M: Mem>(gas: u64, regs: &mut Regs, m: &mut M, c: &mut AccCtx) -> (HostStatus, u64) {
    let (o, z) = (regs[8], regs[9]);
    match charge(gas, add_gas(3980, mem_gas(2264, z))) {
        None => (HostStatus::Oog, 0),
        Some(left) => {
            if z >= REQUEST_LEN_BOUND {
                regs[7] = HUH;
                return (HostStatus::Cont, left);
            }
            let i = match read_mem(m, o, z) {
                None => return (HostStatus::Panic, left),
                Some(i) => i,
            };
            let s = tgt(regs[7], c.x.id);
            regs[7] = if s > u32::MAX as u64 { WHO } else { provide_checked::<Hs>(&mut c.x, s as u32, i, z) };
            (HostStatus::Cont, left)
        }
    }
}

/// `provide`'s checks and commit on $x$ for a service id $s$.
fn provide_checked<Hs: Blake2b256>(x: &mut Implications, s: u32, i: Vec<u8>, z: u64) -> u64 {
    let h = Hs::hash256(&i);
    let empty = match x.state.accounts.get(&s) {
        None => return WHO,
        Some(a) => match a.request_get::<Hs>(&h, z) {
            Some(t) => t.len() == 0,
            None => false,
        },
    };
    if !empty {
        return HUH;
    }
    let (found, k) = prov_find(&x.provisions, s, &i);
    if found {
        return HUH;
    }
    let p = Provision { service: s, blob: i };
    if k == x.provisions.len() {
        x.provisions.push(p);
    } else {
        x.provisions.insert(k, p);
    }
    OK
}
