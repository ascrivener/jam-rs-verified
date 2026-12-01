//! $\Delta_*$, the parallel accumulation of one round (GP v0.8.1 eq. `accpar`), as jam-lean's
//! `JAM.accPar` defines it. Proved equal to jam-lean in `lean/Refines/JamAccumulate/Delta.lean`.
//!
//! Every needed service's $\Delta_1$ outcome is computed once (`run_needed`), then $N$ is applied to each
//! (`acc_outcomes`); everything else reads those outcomes by service (`acc_ref`).

use crate::ctx::{PartialState, Provision};
use crate::invoke::Invoke;
use crate::accumulation::AccumulationError;
use crate::host::accumulate::{get_or_zero, prov_find};
use crate::outer::{collect_step, discarded, integrate_provisions, pick, AccOut};
use crate::psi_a::acc_one;
use jam_account::{effective_supervisor, Accounts};
use jam_hash::Blake2b256;
use jam_codec::WorkReport;
use jam_collections::{SortedMap, SortedSet};
use jam_pvm::mem::Mem;
use jam_work::{DeferredTransfer, Params};

/// The services of one report's digests, added to `ss`.
pub fn add_report_services(w: &WorkReport, ss: SortedSet<u32>) -> SortedSet<u32> {
    let mut ss = ss;
    let mut j: usize = 0;
    while j < w.digests.len() {
        ss.insert(w.digests[j].service);
        j += 1;
    }
    ss
}

/// $\mathbf{s}$: the services with digests, free gas or incoming transfers, ascending.
pub fn services(t: &[DeferredTransfer], r: &[WorkReport], f: &SortedMap<u32, u64>) -> SortedSet<u32> {
    let mut ss: SortedSet<u32> = SortedSet::empty();
    let mut i: usize = 0;
    while i < r.len() {
        ss = add_report_services(&r[i], ss);
        i += 1;
    }
    let fs = f.as_slice();
    let mut k: usize = 0;
    while k < fs.len() {
        ss.insert(fs[k].key);
        k += 1;
    }
    let mut k2: usize = 0;
    while k2 < t.len() {
        ss.insert(t[k2].dest);
        k2 += 1;
    }
    ss
}

/// The services whose $\Delta_1$ outcome $\Delta_*$ reads: $\mathbf{s}$, their effective supervisors,
/// every account's effective supervisor, the manager, delegator and registrar, and the assigners.
pub fn needed(e: &PartialState, ss: &[u32]) -> SortedSet<u32> {
    let d = &e.accounts;
    let mut n: SortedSet<u32> = SortedSet::empty();
    let mut i: usize = 0;
    while i < ss.len() {
        n.insert(ss[i]);
        n.insert(effective_supervisor(d, ss[i]));
        i += 1;
    }
    let ds = d.as_slice();
    let mut k: usize = 0;
    while k < ds.len() {
        n.insert(effective_supervisor(d, ds[k].key));
        k += 1;
    }
    n.insert(e.manager);
    n.insert(e.delegator);
    n.insert(e.registrar);
    let mut c: usize = 0;
    while c < e.assigners.len() {
        n.insert(e.assigners[c]);
        c += 1;
    }
    n
}

/// One outcome per service: $\Delta_1$'s result, or $N$'s.
pub struct Outcome {
    pub service: u32,
    pub out: AccOut,
}

/// $\Delta_1$ of every service in `ns`, in order.
pub fn run_needed<I: Invoke<M>, M: Mem, H: Blake2b256>(
    inv: &mut I,
    params: &Params,
    entropy: &[u8; 32],
    slot: u32,
    e: &PartialState,
    t: &[DeferredTransfer],
    r: &[WorkReport],
    f: &SortedMap<u32, u64>,
    ns: &[u32],
) -> Vec<Outcome> {
    let mut v: Vec<Outcome> = Vec::new();
    let mut i: usize = 0;
    while i < ns.len() {
        let out = acc_one::<I, M, H>(inv, params, entropy, slot, e, t, r, f, ns[i]);
        v.push(Outcome { service: ns[i], out });
        i += 1;
    }
    v
}

/// The outcome of service `s`, if it is among `v`.
pub fn find_out(v: &[Outcome], s: u32) -> Option<&AccOut> {
    let mut i: usize = 0;
    while i < v.len() {
        if v[i].service == s {
            return Some(&v[i].out);
        }
        i += 1;
    }
    None
}

/// A copy of an outcome, field by field.
pub fn clone_out(o: &AccOut) -> AccOut {
    AccOut {
        state: o.state.clone(),
        modified: o.modified.clone(),
        xfers: o.xfers.clone(),
        yield_: o.yield_,
        gas_used: o.gas_used,
        provisions: o.provisions.clone(),
    }
}

/// $N$'s discarded outcome: the round's input state, nothing modified, no transfers or yield, and
/// the outcome's gas use and provisions.
pub fn discard_out(e: &PartialState, o: &AccOut) -> AccOut {
    AccOut {
        state: e.clone(),
        modified: SortedSet::empty(),
        xfers: Vec::new(),
        yield_: None,
        gas_used: o.gas_used,
        provisions: o.provisions.clone(),
    }
}

/// Whether $N$ discards service `s`'s outcome `os`, given the raw outcomes (an absent supervisor
/// outcome modified nothing).
pub fn discards(e: &PartialState, raw: &[Outcome], s: u32, os: &AccOut) -> bool {
    let u = effective_supervisor(&e.accounts, s);
    match find_out(raw, u) {
        Some(ou) => discarded(s, u, os, ou),
        None => false,
    }
}

/// $N$ applied to raw outcome `i`.
pub fn n_out(e: &PartialState, raw: &[Outcome], i: usize) -> AccOut {
    if discards(e, raw, raw[i].service, &raw[i].out) {
        discard_out(e, &raw[i].out)
    } else {
        clone_out(&raw[i].out)
    }
}

/// $N$ applied to every raw outcome.
pub fn acc_outcomes(e: &PartialState, raw: &[Outcome]) -> Vec<Outcome> {
    let mut v: Vec<Outcome> = Vec::new();
    let mut i: usize = 0;
    while i < raw.len() {
        let out = n_out(e, raw, i);
        v.push(Outcome { service: raw[i].service, out });
        i += 1;
    }
    v
}

/// The ($N$-applied) outcome of service `s`; `None` for a service outside the needed set, whose
/// outcome is the input state with nothing done.
pub fn acc_ref(accs: &[Outcome], s: u32) -> Option<&AccOut> {
    find_out(accs, s)
}

/// Service `s`'s gas use (0 for an absent outcome).
pub fn gas_of(accs: &[Outcome], s: u32) -> u64 {
    match acc_ref(accs, s) {
        Some(o) => o.gas_used,
        None => 0,
    }
}

/// $\mathbf{u}$: each accumulated service's gas use.
pub fn gas_list(accs: &[Outcome], ss: &[u32]) -> Vec<(u32, u64)> {
    let mut v: Vec<(u32, u64)> = Vec::new();
    let mut i: usize = 0;
    while i < ss.len() {
        let g = gas_of(accs, ss[i]);
        v.push((ss[i], g));
        i += 1;
    }
    v
}

/// The yield of service `s`'s outcome.
pub fn yield_of(accs: &[Outcome], s: u32) -> Option<[u8; 32]> {
    match acc_ref(accs, s) {
        Some(o) => o.yield_,
        None => None,
    }
}

/// $\mathbf{b}$: the accumulated services' yields.
pub fn yields(accs: &[Outcome], ss: &[u32]) -> Vec<(u32, [u8; 32])> {
    let mut v: Vec<(u32, [u8; 32])> = Vec::new();
    let mut i: usize = 0;
    while i < ss.len() {
        match yield_of(accs, ss[i]) {
            Some(y) => v.push((ss[i], y)),
            None => {}
        }
        i += 1;
    }
    v
}

/// Service `s`'s outcome's transfers (none for an absent outcome).
pub fn xfers_of(accs: &[Outcome], s: u32) -> Vec<DeferredTransfer> {
    match acc_ref(accs, s) {
        Some(o) => o.xfers.clone(),
        None => Vec::new(),
    }
}

/// `v` with `w` appended.
pub fn append_xfers(v: Vec<DeferredTransfer>, w: &[DeferredTransfer]) -> Vec<DeferredTransfer> {
    let mut v = v;
    let mut k: usize = 0;
    while k < w.len() {
        v.push(w[k].clone());
        k += 1;
    }
    v
}

/// $\mathbf{t}'$: the accumulated services' transfers, in order.
pub fn xfers_out(accs: &[Outcome], ss: &[u32]) -> Vec<DeferredTransfer> {
    let mut v: Vec<DeferredTransfer> = Vec::new();
    let mut i: usize = 0;
    while i < ss.len() {
        let w = xfers_of(accs, ss[i]);
        v = append_xfers(v, &w);
        i += 1;
    }
    v
}

/// A copy of account `k` of `d`, if any.
pub fn get_account(d: &Accounts, k: u32) -> Option<jam_account::ServiceAccount> {
    match d.get(&k) {
        Some(a) => Some(a.clone()),
        None => None,
    }
}

/// The account `k` in service `s`'s outcome state (the input state for an absent outcome).
pub fn account_in(e: &PartialState, accs: &[Outcome], s: u32, k: u32) -> Option<jam_account::ServiceAccount> {
    match acc_ref(accs, s) {
        Some(o) => get_account(&o.state.accounts, k),
        None => get_account(&e.accounts, k),
    }
}

/// Whether service `s`'s outcome modified `k`.
pub fn modified_in(accs: &[Outcome], s: u32, k: u32) -> bool {
    match acc_ref(accs, s) {
        Some(o) => o.modified.contains(&k),
        None => false,
    }
}

/// $M(s)$: `s`'s account from its own outcome if it modified it, else from its effective
/// supervisor's.
pub fn m_of(e: &PartialState, accs: &[Outcome], s: u32) -> Option<jam_account::ServiceAccount> {
    if modified_in(accs, s, s) {
        account_in(e, accs, s, s)
    } else {
        account_in(e, accs, effective_supervisor(&e.accounts, s), s)
    }
}

/// $\mathbf{m}$: $M(s)$ for every existing account $s$ that it keeps.
pub fn m_map(e: &PartialState, accs: &[Outcome]) -> Accounts {
    let ds = e.accounts.as_slice();
    let mut m: Accounts = SortedMap::empty();
    let mut k: usize = 0;
    while k < ds.len() {
        match m_of(e, accs, ds[k].key) {
            Some(a) => m.insert(ds[k].key, a),
            None => {}
        }
        k += 1;
    }
    m
}

/// Service `s`'s outcome accounts (the input accounts for an absent outcome).
pub fn accounts_of(e: &PartialState, accs: &[Outcome], s: u32) -> Accounts {
    match acc_ref(accs, s) {
        Some(o) => o.state.accounts.clone(),
        None => e.accounts.clone(),
    }
}

/// $\mathbf{n}$ over the accumulated services, or the conflict.
pub fn new_accounts(e: &PartialState, accs: &[Outcome], ss: &[u32]) -> Result<Accounts, AccumulationError> {
    let mut n: Accounts = SortedMap::empty();
    let mut i: usize = 0;
    while i < ss.len() {
        let a = accounts_of(e, accs, ss[i]);
        match collect_step(&e.accounts, &n, &a) {
            Ok(n2) => n = n2,
            Err(err) => return Err(err),
        }
        i += 1;
    }
    Ok(n)
}

/// `m` with the entries of `n` inserted.
pub fn merge_new(m: Accounts, n: &Accounts) -> Accounts {
    let mut m = m;
    let ns = n.as_slice();
    let mut k: usize = 0;
    while k < ns.len() {
        m.insert(ns[k].key, ns[k].value.clone());
        k += 1;
    }
    m
}

/// Service `s`'s outcome's assigner for core `c` (0 past the end).
pub fn assigner_in(e: &PartialState, accs: &[Outcome], s: u32, c: usize) -> u32 {
    match acc_ref(accs, s) {
        Some(o) => get_or_zero(&o.state.assigners, c as u64),
        None => get_or_zero(&e.assigners, c as u64),
    }
}

/// A copy of queue `c` of `q` ($[]$ past the end).
pub fn queue_at(q: &[Vec<[u8; 32]>], c: usize) -> Vec<[u8; 32]> {
    if c < q.len() {
        q[c].clone()
    } else {
        Vec::new()
    }
}

/// Service `s`'s outcome's authorizer queue for core `c`.
pub fn queue_in(e: &PartialState, accs: &[Outcome], s: u32, c: usize) -> Vec<[u8; 32]> {
    match acc_ref(accs, s) {
        Some(o) => queue_at(&o.state.auth_queue, c),
        None => queue_at(&e.auth_queue, c),
    }
}

/// Service `s`'s outcome's staging set.
pub fn staging_in(e: &PartialState, accs: &[Outcome], s: u32) -> Vec<[u8; 336]> {
    match acc_ref(accs, s) {
        Some(o) => o.state.staging.clone(),
        None => e.staging.clone(),
    }
}

/// Service `s`'s outcome's manager, delegator and registrar.
pub fn privileges_in(e: &PartialState, accs: &[Outcome], s: u32) -> (u32, u32, u32) {
    match acc_ref(accs, s) {
        Some(o) => (o.state.manager, o.state.delegator, o.state.registrar),
        None => (e.manager, e.delegator, e.registrar),
    }
}

/// Service `s`'s outcome's always-accumulate map.
pub fn always_in(e: &PartialState, accs: &[Outcome], s: u32) -> SortedMap<u32, u64> {
    match acc_ref(accs, s) {
        Some(o) => o.state.always_acc.clone(),
        None => e.always_acc.clone(),
    }
}

/// $\Delta_*$'s privileges, staging set and authorizer queue (GP v0.8.1 eq. `accpar`, $X(s)$ and $R$),
/// with the merged accounts.
pub fn privileged_state(e: &PartialState, accs: &[Outcome], accounts: Accounts) -> PartialState {
    let mut assigners: Vec<u32> = Vec::new();
    let mut c: usize = 0;
    while c < e.assigners.len() {
        let o = e.assigners[c];
        let a1 = assigner_in(e, accs, e.manager, c);
        let a2 = assigner_in(e, accs, o, c);
        assigners.push(pick(o, a1, a2));
        c += 1;
    }
    let mut auth_queue: Vec<Vec<[u8; 32]>> = Vec::new();
    let mut c2: usize = 0;
    while c2 < e.auth_queue.len() {
        let o = get_or_zero(&e.assigners, c2 as u64);
        auth_queue.push(queue_in(e, accs, o, c2));
        c2 += 1;
    }
    let (m_star, v_star, r_star) = privileges_in(e, accs, e.manager);
    let (_, v_v, _) = privileges_in(e, accs, e.delegator);
    let (_, _, r_r) = privileges_in(e, accs, e.registrar);
    PartialState {
        accounts,
        staging: staging_in(e, accs, e.delegator),
        auth_queue,
        manager: m_star,
        assigners,
        delegator: pick(e.delegator, v_star, v_v),
        registrar: pick(e.registrar, r_star, r_r),
        always_acc: always_in(e, accs, e.manager),
    }
}

/// `p` (strictly ascending) with `x` inserted in order, unless present.
pub fn prov_insert_one(p: Vec<Provision>, x: &Provision) -> Vec<Provision> {
    let mut p = p;
    let (found, k) = prov_find(&p, x.service, &x.blob);
    if !found {
        let y = x.clone();
        if k == p.len() {
            p.push(y);
        } else {
            p.insert(k, y);
        }
    }
    p
}

/// `p ∪ q` for strictly ascending provisions.
pub fn prov_union(p: Vec<Provision>, q: &[Provision]) -> Vec<Provision> {
    let mut p = p;
    let mut k: usize = 0;
    while k < q.len() {
        p = prov_insert_one(p, &q[k]);
        k += 1;
    }
    p
}

/// Service `s`'s outcome's provisions (none for an absent outcome).
pub fn provisions_of(accs: &[Outcome], s: u32) -> Vec<Provision> {
    match acc_ref(accs, s) {
        Some(o) => o.provisions.clone(),
        None => Vec::new(),
    }
}

/// The union of the accumulated services' provisions, strictly ascending.
pub fn provisions_union(accs: &[Outcome], ss: &[u32]) -> Vec<Provision> {
    let mut p: Vec<Provision> = Vec::new();
    let mut i: usize = 0;
    while i < ss.len() {
        let q = provisions_of(accs, ss[i]);
        p = prov_union(p, &q);
        i += 1;
    }
    p
}

/// $\Delta_*(\mathbf{e}, \mathbf{t}, \mathbf{r}, \mathbf{f})$ (GP v0.8.1 eq. `accpar`): accumulate every service
/// with work, free gas or incoming transfers, and merge the results: the post-state, the transfers
/// $\mathbf{t}'$, the yields $\mathbf{b}$ and the gas uses $\mathbf{u}$; or the new-service conflict.
///
/// Refines `JAM.accPar params entropy slot e t r f`.
pub fn acc_par<I: Invoke<M>, M: Mem, H: Blake2b256>(
    inv: &mut I,
    params: &Params,
    entropy: &[u8; 32],
    slot: u32,
    e: &PartialState,
    t: &[DeferredTransfer],
    r: &[WorkReport],
    f: &SortedMap<u32, u64>,
) -> Result<(PartialState, Vec<DeferredTransfer>, Vec<(u32, [u8; 32])>, Vec<(u32, u64)>), AccumulationError> {
    let ss_set = services(t, r, f);
    let ns_set = needed(e, ss_set.as_slice());
    let raw = run_needed::<I, M, H>(inv, params, entropy, slot, e, t, r, f, ns_set.as_slice());
    let accs = acc_outcomes(e, &raw);
    let ss = ss_set.as_slice();
    let u = gas_list(&accs, ss);
    let b = yields(&accs, ss);
    let t2 = xfers_out(&accs, ss);
    let m = m_map(e, &accs);
    let n = match new_accounts(e, &accs, ss) {
        Ok(n) => n,
        Err(err) => return Err(err),
    };
    let merged = merge_new(m, &n);
    let p = provisions_union(&accs, ss);
    let accounts = integrate_provisions::<H>(&merged, slot, &p);
    let st = privileged_state(e, &accs, accounts);
    Ok((st, t2, b, u))
}
