//! $\Delta_+$, the sequential accumulation (GP v0.8.1 eq. `accseq`), as jam-lean's `JAM.accSeq` defines
//! it: accumulate as many reports as fit in the gas, with the transfers $T$ lets through, then recurse
//! with the deferred ones and those this round produced. `fuel` bounds the rounds (jam-lean note A47);
//! it is `u128` because jam-lean's round count $|R^*| + g/575 + 2$ can exceed $2^{64}$.
//! Gas is `i128`: jam-lean's is an `Int`, and the block's gas can exceed $2^{64}$ (finding F1).
//! Proved equal to jam-lean in `lean/Refines/JamAccumulate/Seq.lean`.

use crate::accumulation::AccumulationError;
use jam_hash::Blake2b256;
use crate::ctx::PartialState;
use crate::delta::acc_par;
use crate::invoke::Invoke;
use crate::outer::partition_xfers;
use jam_codec::WorkReport;
use jam_collections::SortedMap;
use jam_pvm::mem::Mem;
use jam_work::{DeferredTransfer, Params};

/// $\sum \mathbf{t}_g + \sum \mathbf{f}$: the gas the transfers and free gas take before any report.
pub fn fixed_gas(t: &[DeferredTransfer], f: &SortedMap<u32, u64>) -> i128 {
    let mut g: i128 = 0;
    let mut k: usize = 0;
    while k < t.len() {
        g = g + t[k].gas as i128;
        k += 1;
    }
    let fs = f.as_slice();
    let mut j: usize = 0;
    while j < fs.len() {
        g = g + fs[j].value as i128;
        j += 1;
    }
    g
}

/// The gas limits of report `w`'s digests.
pub fn report_gas_limit(w: &WorkReport) -> i128 {
    let mut g: i128 = 0;
    let mut j: usize = 0;
    while j < w.digests.len() {
        g = g + w.digests[j].gas_limit as i128;
        j += 1;
    }
    g
}

/// $i$: the largest $k \le |\mathbf{r}|$ whose first $k$ reports' gas limits fit in `g` after `fixed`
/// (0 if none does).
pub fn reports_that_fit(r: &[WorkReport], fixed: i128, g: i128) -> usize {
    let mut best: usize = 0;
    let mut pre: i128 = 0;
    let mut k: usize = 0;
    while k < r.len() {
        best = fit_or(pre, fixed, g, k, best);
        pre = pre + report_gas_limit(&r[k]);
        k += 1;
    }
    fit_or(pre, fixed, g, r.len(), best)
}

/// `k` if `pre + fixed <= g`, else `best`.
pub fn fit_or(pre: i128, fixed: i128, g: i128, k: usize, best: usize) -> usize {
    if pre + fixed <= g {
        k
    } else {
        best
    }
}

/// The services of the first `i` reports' digests, then the free-gas services.
pub fn round_services(r: &[WorkReport], i: usize, f: &SortedMap<u32, u64>) -> Vec<u32> {
    let mut v: Vec<u32> = Vec::new();
    let mut k: usize = 0;
    while k < i {
        v = push_report_services(&r[k], v);
        k += 1;
    }
    let fs = f.as_slice();
    let mut j: usize = 0;
    while j < fs.len() {
        v.push(fs[j].key);
        j += 1;
    }
    v
}

/// `v` with report `w`'s digest services appended.
pub fn push_report_services(w: &WorkReport, v: Vec<u32>) -> Vec<u32> {
    let mut v = v;
    let mut j: usize = 0;
    while j < w.digests.len() {
        v.push(w.digests[j].service);
        j += 1;
    }
    v
}

/// The gas the round's transfers carry, less the gas it used.
pub fn gas_after(g: i128, t: &[DeferredTransfer], u: &[(u32, u64)]) -> i128 {
    let mut x = g;
    let mut k: usize = 0;
    while k < t.len() {
        x = x + t[k].gas as i128;
        k += 1;
    }
    let mut j: usize = 0;
    while j < u.len() {
        x = x - u[j].1 as i128;
        j += 1;
    }
    x
}

/// `a ++ b` for transfers.
pub fn concat_xfers(a: &[DeferredTransfer], b: &[DeferredTransfer]) -> Vec<DeferredTransfer> {
    let mut v: Vec<DeferredTransfer> = Vec::new();
    let mut k: usize = 0;
    while k < a.len() {
        v.push(a[k].clone());
        k += 1;
    }
    let mut j: usize = 0;
    while j < b.len() {
        v.push(b[j].clone());
        j += 1;
    }
    v
}

/// `a ++ b` for yields.
pub fn append_yields(a: Vec<(u32, [u8; 32])>, b: &[(u32, [u8; 32])]) -> Vec<(u32, [u8; 32])> {
    let mut a = a;
    let mut k: usize = 0;
    while k < b.len() {
        a.push(b[k]);
        k += 1;
    }
    a
}

/// `a ++ b` for gas uses.
pub fn append_gas(a: Vec<(u32, u64)>, b: &[(u32, u64)]) -> Vec<(u32, u64)> {
    let mut a = a;
    let mut k: usize = 0;
    while k < b.len() {
        a.push(b[k]);
        k += 1;
    }
    a
}

/// The outputs of $\Delta_+$: the number of reports accumulated, the post-state, the yields, the gas
/// uses and the transfers accumulated.
pub type SeqOut = (usize, PartialState, Vec<(u32, [u8; 32])>, Vec<(u32, u64)>, Vec<DeferredTransfer>);

/// `a ++ b` for transfers, appending to `a` in place.
pub fn append_xfers(a: Vec<DeferredTransfer>, b: &[DeferredTransfer]) -> Vec<DeferredTransfer> {
    let mut a = a;
    let mut k: usize = 0;
    while k < b.len() {
        a.push(b[k].clone());
        k += 1;
    }
    a
}

/// $\Delta_+(g, \mathbf{t}, \mathbf{r}, \mathbf{e}, \mathbf{f})$ (GP v0.8.1 eq. `accseq`) with at most `fuel`
/// rounds: `FuelExhausted` when it runs out (jam-lean note A47).
///
/// A loop over the rounds, not recursion (one stack frame per round overflowed on long blocks): the
/// outputs of the rounds so far are kept in `b_acc`, `u_acc` and `t_acc`, and each round's are
/// appended after it, so the result is the recursion's `b* ++ b` (and so on) in the same order.
///
/// Refines `JAM.accSeq params entropy slot fuel g t r e f`.
pub fn acc_seq<I: Invoke<M>, M: Mem, H: Blake2b256>(
    inv: &mut I,
    params: &Params,
    entropy: &[u8; 32],
    slot: u32,
    fuel: u128,
    g: i128,
    t: &[DeferredTransfer],
    r: &[WorkReport],
    e: PartialState,
    f: &SortedMap<u32, u64>,
) -> Result<SeqOut, AccumulationError> {
    let empty: SortedMap<u32, u64> = SortedMap::empty();
    let mut fuel = fuel;
    let mut g = g;
    let mut tc: Vec<DeferredTransfer> = append_xfers(Vec::new(), t);
    let mut ofs: usize = 0;
    let mut e = e;
    let mut first = true;
    let mut j_acc: usize = 0;
    let mut b_acc: Vec<(u32, [u8; 32])> = Vec::new();
    let mut u_acc: Vec<(u32, u64)> = Vec::new();
    let mut t_acc: Vec<DeferredTransfer> = Vec::new();
    loop {
        if fuel == 0 {
            return Err(AccumulationError::FuelExhausted);
        }
        let fc: &SortedMap<u32, u64> = if first { f } else { &empty };
        let rc = &r[ofs..r.len()];
        let fixed = fixed_gas(&tc, fc);
        let i = reports_that_fit(rc, fixed, g);
        let svcs = round_services(rc, i, fc);
        let (bang, q) = partition_xfers(&svcs, &e.accounts, &tc);
        let n = i + bang.len() + fc.len();
        if n == 0 {
            return Ok((j_acc, e, b_acc, u_acc, t_acc));
        }
        let (e_star, t_star, b_star, u_star) = match acc_par::<I, M, H>(inv, params, entropy, slot, &e, &bang, &rc[0..i], fc) {
            Ok(x) => x,
            Err(err) => return Err(err),
        };
        g = gas_after(g, &t_star, &u_star);
        tc = concat_xfers(&q, &t_star);
        b_acc = append_yields(b_acc, &b_star);
        u_acc = append_gas(u_acc, &u_star);
        t_acc = append_xfers(t_acc, &bang);
        j_acc += i;
        ofs += i;
        e = e_star;
        first = false;
        fuel -= 1;
    }
}
