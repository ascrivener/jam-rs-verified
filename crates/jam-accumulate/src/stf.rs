//! The accumulation STF (GP v0.8.1 §12.2, eq. `accumulation`): the ready queue, $\Delta_+$ once, the
//! statistics $\mathbf{S}$, $\xi'$, $\omega'$ and $\theta'$, line by line as jam-lean's
//! `JAM.accumulate`.
//!
//! Refinement: `Refines.JamAccumulate.Stf.accumulate_spec`.

use crate::accumulation::{AccResult, AccStat, AccState, AccumulationError, ReadyEntry};
use jam_hash::Blake2b256;
use crate::invoke::Invoke;
use crate::queue::{clone_report, clone_set, edit_queue, hash_lt, insert_sorted, pkgs, ready_order, set_of, deps};
use crate::seq::acc_seq;
use jam_codec::{Hash, HashSet, WorkReport};
use jam_pvm::mem::Mem;
use jam_work::Params;

/// $\Omega_T$, the `transfer` base gas cost (jam-lean `Constants.CgasT`), which jam-lean's round
/// bound divides by.
const GAS_T: i128 = 575;

/// A copy of a ready-queue entry.
pub fn clone_entry(e: &ReadyEntry) -> ReadyEntry {
    ReadyEntry { report: clone_report(&e.report), deps: clone_set(&e.deps) }
}

/// $\bigcup \mathbf{x}$ over the accumulated history, as a set.
pub fn union_all(xs: &[HashSet]) -> HashSet {
    let mut v: Vec<Hash> = Vec::new();
    let mut i: usize = 0;
    while i < xs.len() {
        let s = xs[i].as_slice();
        let mut j: usize = 0;
        while j < s.len() {
            v = insert_sorted(&v, &s[j]);
            j += 1;
        }
        i += 1;
    }
    set_of(v)
}

/// Whether a report has neither prerequisites nor segment-root lookups ($\mathbf{R}^!$).
pub fn no_deps(r: &WorkReport) -> bool {
    r.context.prerequisites.as_slice().is_empty() && r.segment_root_lookup.as_slice().is_empty()
}

/// Appends copies of the entries of the queues `qs[from..to]`.
pub fn push_flat(out: &mut Vec<ReadyEntry>, qs: &[Vec<ReadyEntry>], from: usize, to: usize) {
    let mut i = from;
    while i < to {
        let q = &qs[i];
        let mut j: usize = 0;
        while j < q.len() {
            out.push(clone_entry(&q[j]));
            j += 1;
        }
        i += 1;
    }
}

/// The setup of jam-lean's `accumulate` (`Spec.Acc.accPrep`): $\mathbf{R}^*$, the queue $\mathbf{R}^Q$ of
/// the new reports with dependencies, the gas $g$ and the round bound.
pub fn acc_prep(
    params: &Params,
    pre: &AccState,
    slot: u32,
    reports: &[WorkReport],
) -> (Vec<WorkReport>, Vec<ReadyEntry>, i128, u128) {
    let e = params.epoch_len;
    let m = if e == 0 { slot } else { slot % e };
    let accumulated_all = union_all(&pre.accumulated);
    let mut r_bang: Vec<WorkReport> = Vec::new();
    let mut with_deps: Vec<ReadyEntry> = Vec::new();
    let mut i: usize = 0;
    while i < reports.len() {
        if no_deps(&reports[i]) {
            r_bang.push(clone_report(&reports[i]));
        } else {
            with_deps.push(deps(&reports[i]));
        }
        i += 1;
    }
    let r_q = edit_queue(&with_deps, &accumulated_all);
    // (ω_{m..} ++ ω_{..m}) flattened, then R^Q; `drop`/`take` clamp at the queue's length, as in Lean.
    let n = pre.ready.len();
    let mm = if (m as usize) < n { m as usize } else { n };
    let mut q_in: Vec<ReadyEntry> = Vec::new();
    push_flat(&mut q_in, &pre.ready, mm, n);
    push_flat(&mut q_in, &pre.ready, 0, mm);
    let mut j: usize = 0;
    while j < r_q.len() {
        q_in.push(clone_entry(&r_q[j]));
        j += 1;
    }
    let q = edit_queue(&q_in, &pkgs(&r_bang));
    let ordered = ready_order(&q);
    let mut r_star = r_bang;
    let mut k: usize = 0;
    while k < ordered.len() {
        r_star.push(clone_report(&ordered[k]));
        k += 1;
    }
    let mut z: i128 = 0;
    let f = pre.pstate.always_acc.as_slice();
    let mut l: usize = 0;
    while l < f.len() {
        z += f[l].value as i128;
        l += 1;
    }
    let a = params.report_acc_gas as i128 * params.core_count as i128 + z;
    let b = params.block_acc_gas as i128;
    let g = if b >= a { b } else { a };
    let rounds = r_star.len() as u128 + (g / GAS_T) as u128 + 2;
    (r_star, r_q, g, rounds)
}

/// Whether `(s, h)` precedes `(t, k)`: service, then hash.
pub fn out_lt(a: &(u32, Hash), b: &(u32, Hash)) -> bool {
    a.0 < b.0 || (a.0 == b.0 && hash_lt(&a.1, &b.1))
}

/// $\theta'$: the outputs as a set of (service, hash), in ascending order.
pub fn sort_outputs(b: &[(u32, Hash)]) -> Vec<(u32, Hash)> {
    let mut out: Vec<(u32, Hash)> = Vec::new();
    let mut i: usize = 0;
    while i < b.len() {
        let x = b[i];
        let mut p: usize = 0;
        while p < out.len() && out_lt(&out[p], &x) {
            p += 1;
        }
        if p == out.len() {
            out.push(x);
        } else if out_lt(&x, &out[p]) {
            out.insert(p, x);
        }
        i += 1;
    }
    out
}

/// Inserts `s` into the ascending, duplicate-free `v`.
pub fn insert_u32(v: &mut Vec<u32>, s: u32) {
    let mut p: usize = 0;
    while p < v.len() && v[p] < s {
        p += 1;
    }
    if p == v.len() {
        v.push(s);
    } else if v[p] != s {
        v.insert(p, s);
    }
}

/// $\mathbf{S}$: for each service touched, the digests accumulated $N$, the transfers received $T$
/// and the gas used $G$, omitting all-zero entries, in ascending order of service.
pub fn acc_stats(
    accounted: &[WorkReport],
    t: &[jam_work::DeferredTransfer],
    u: &[(u32, u64)],
) -> Vec<(u32, AccStat)> {
    let mut svcs: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    while i < accounted.len() {
        let ds = &accounted[i].digests;
        let mut j: usize = 0;
        while j < ds.len() {
            insert_u32(&mut svcs, ds[j].service);
            j += 1;
        }
        i += 1;
    }
    let mut k: usize = 0;
    while k < t.len() {
        insert_u32(&mut svcs, t[k].dest);
        k += 1;
    }
    let mut l: usize = 0;
    while l < u.len() {
        insert_u32(&mut svcs, u[l].0);
        l += 1;
    }
    let mut out: Vec<(u32, AccStat)> = Vec::new();
    let mut x: usize = 0;
    while x < svcs.len() {
        let s = svcs[x];
        let mut n: u64 = 0;
        let mut a: usize = 0;
        while a < accounted.len() {
            let ds = &accounted[a].digests;
            let mut b: usize = 0;
            while b < ds.len() {
                if ds[b].service == s {
                    n += 1;
                }
                b += 1;
            }
            a += 1;
        }
        let mut tt: u64 = 0;
        let mut c: usize = 0;
        while c < t.len() {
            if t[c].dest == s {
                tt += 1;
            }
            c += 1;
        }
        let mut gg: u128 = 0;
        let mut d: usize = 0;
        while d < u.len() {
            if u[d].0 == s {
                gg += u[d].1 as u128;
            }
            d += 1;
        }
        if !(n == 0 && tt == 0 && gg == 0) {
            out.push((s, AccStat { digests: n as u32, transfers: tt, gas: gg as u64 }));
        }
        x += 1;
    }
    out
}

/// The accumulation STF: from the prior accumulation state `pre` and the newly available reports,
/// run $\Delta_+$ once and update $\omega$, $\xi$, the accounts' last-accumulation slots, and $\theta$.
///
/// Refines `JAM.accumulate`.
pub fn accumulate<I: Invoke<M>, M: Mem, H: Blake2b256>(
    inv: &mut I,
    params: &Params,
    pre: AccState,
    slot: u32,
    reports: &[WorkReport],
) -> Result<AccResult, AccumulationError> {
    let (r_star, r_q, g, rounds) = acc_prep(params, &pre, slot, reports);
    let f = pre.pstate.always_acc.clone();
    let AccState { slot: pre_slot, entropy, ready: pre_ready, accumulated: pre_acc, pstate } = pre;
    let (n, e1, b, u, t) = match acc_seq::<I, M, H>(inv, params, &entropy, slot, rounds, g, &[], &r_star, pstate, &f) {
        Ok(x) => x,
        Err(err) => return Err(err),
    };
    let accounted = &r_star[0..n];
    let stats = acc_stats(accounted, &t, &u);
    let mut e2 = e1;
    let mut i: usize = 0;
    while i < stats.len() {
        match e2.accounts.get_mut(&stats[i].0) {
            Some(a) => a.last_acc = slot,
            None => {}
        }
        i += 1;
    }
    let new_acc = pkgs(accounted);
    let mut accumulated: Vec<HashSet> = Vec::new();
    let mut j: usize = 1;
    while j < pre_acc.len() {
        accumulated.push(clone_set(&pre_acc[j]));
        j += 1;
    }
    let ep = params.epoch_len;
    let m = if ep == 0 { slot } else { slot % ep };
    let elapsed = if slot >= pre_slot { slot - pre_slot } else { 0 };
    let mut ready: Vec<Vec<ReadyEntry>> = Vec::new();
    let mut idx: u32 = 0;
    while idx < ep {
        // i = (m − idx) mod E
        let k = ((m as u64 + ep as u64 - idx as u64) % ep as u64) as u32;
        if k == 0 {
            ready.push(edit_queue(&r_q, &new_acc));
        } else if k < elapsed {
            ready.push(Vec::new());
        } else if (idx as usize) < pre_ready.len() {
            ready.push(edit_queue(&pre_ready[idx as usize], &new_acc));
        } else {
            ready.push(Vec::new());
        }
        idx += 1;
    }
    accumulated.push(new_acc);
    let outputs = sort_outputs(&b);
    Ok(AccResult {
        state: AccState { slot, entropy, ready, accumulated, pstate: e2 },
        stats,
        outputs,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn h(b: u8) -> Hash {
        let mut x = [0u8; 32];
        x[0] = b;
        x
    }

    #[test]
    fn insert_u32_sorted_unique() {
        let mut v = Vec::new();
        for s in [5u32, 1, 3, 5, 1, 9] {
            insert_u32(&mut v, s);
        }
        assert_eq!(v, vec![1, 3, 5, 9]);
    }

    #[test]
    fn outputs_sorted_deduplicated() {
        let b = [(2u32, h(1)), (1, h(9)), (2, h(0)), (1, h(9)), (2, h(1))];
        assert_eq!(sort_outputs(&b), vec![(1, h(9)), (2, h(0)), (2, h(1))]);
    }

    #[test]
    fn out_lt_service_then_hash() {
        assert!(out_lt(&(1, h(9)), &(2, h(0))));
        assert!(out_lt(&(2, h(0)), &(2, h(1))));
        assert!(!out_lt(&(2, h(1)), &(2, h(1))));
        assert!(!out_lt(&(3, h(0)), &(2, h(9))));
    }

    #[test]
    fn union_of_history() {
        let a = HashSet::from_sorted(vec![h(1), h(3)]).unwrap();
        let b = HashSet::from_sorted(vec![h(2), h(3)]).unwrap();
        let u = union_all(&[a, b]);
        assert_eq!(u.as_slice(), &[h(1), h(2), h(3)]);
        assert!(union_all(&[]).as_slice().is_empty());
    }

    #[test]
    fn stats_skip_all_zero_and_sum_gas() {
        use jam_work::DeferredTransfer;
        let t: [DeferredTransfer; 0] = [];
        // gas uses for services 4 and 7 (7 with zero gas and no digests or transfers is still listed if nonzero)
        let u = [(4u32, 10u64), (7, 0), (4, 5)];
        let s = acc_stats(&[], &t, &u);
        assert_eq!(s.len(), 1);
        assert_eq!(s[0].0, 4);
        assert_eq!((s[0].1.digests, s[0].1.transfers, s[0].1.gas), (0, 0, 15));
    }

    /// **Known divergence from jam-lean, pending the A78 reading** (jam-lean
    /// `docs/upstream-candidates.md`). The gas used counts the gas a service sends with a deferred
    /// transfer (Ω_T charges M_T + l), and that gas comes back as budget in the next round (GP v0.8.1
    /// eq. 12.18), so one service's G(s) can pass 2^64. Case: the manager blesses χ_Z = {A ↦ 2^64 − 1};
    /// in round 1 A sends almost all its gas to itself in a deferred transfer (u₁ = 2^64 − 1), and in
    /// round 2 it uses 1000 of it. jam-lean's G(A) is the natural 2^64 + 999; the Rust wraps it to 999
    /// (`gg as u64`). The block-import theorems exclude this case with the hypothesis `AccStatsGasFit`
    /// (every G(s) < 2^64, the paper's own ℕ_G type, eq. 12.28). The decided reading for A78 saturates
    /// G at 2^64 − 1; this test changes when that lands.
    #[test]
    fn stats_gas_wraps_above_u64_known_divergence_a78() {
        use jam_work::DeferredTransfer;
        let t: [DeferredTransfer; 0] = [];
        let u = [(1u32, u64::MAX), (1, 1000)];
        let s = acc_stats(&[], &t, &u);
        let jam_lean_g: u128 = u64::MAX as u128 + 1000;
        assert_eq!(jam_lean_g, (1u128 << 64) + 999);
        assert_eq!(s[0].1.gas, 999);
        assert_ne!(s[0].1.gas as u128, jam_lean_g);
    }
}
