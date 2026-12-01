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

/// $\Delta_+(g, \mathbf{t}, \mathbf{r}, \mathbf{e}, \mathbf{f})$ (GP v0.8.1 eq. `accseq`) with at most `fuel`
/// rounds: `FuelExhausted` when it runs out (jam-lean note A47).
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
    if fuel == 0 {
        return Err(AccumulationError::FuelExhausted);
    }
    let fixed = fixed_gas(t, f);
    let i = reports_that_fit(r, fixed, g);
    let svcs = round_services(r, i, f);
    let (bang, q) = partition_xfers(&svcs, &e.accounts, t);
    let n = i + bang.len() + f.len();
    if n == 0 {
        return Ok((0, e, Vec::new(), Vec::new(), Vec::new()));
    }
    let (e_star, t_star, b_star, u_star) = match acc_par::<I, M, H>(inv, params, entropy, slot, &e, &bang, &r[0..i], f) {
        Ok(x) => x,
        Err(err) => return Err(err),
    };
    let g_star = gas_after(g, &t_star, &u_star);
    let t_next = concat_xfers(&q, &t_star);
    let empty: SortedMap<u32, u64> = SortedMap::empty();
    let (j, e2, b, u, t_dagger) =
        match acc_seq::<I, M, H>(inv, params, entropy, slot, fuel - 1, g_star, &t_next, &r[i..r.len()], e_star, &empty) {
            Ok(x) => x,
            Err(err) => return Err(err),
        };
    let b_all = append_yields(b_star, &b);
    let u_all = append_gas(u_star, &u);
    let t_all = concat_xfers(&bang, &t_dagger);
    Ok((i + j, e2, b_all, u_all, t_all))
}
