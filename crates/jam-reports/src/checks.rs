//! The conditions on one work report and its anchor (jam-lean `checkReportShape`,
//! `checkReportLoad`, `checkAnchor`).

use crate::{RecentBlock, ReportsError};
use jam_codec::{RefineContext, WorkDigest, WorkReport, WorkResult};
use jam_work::Params;

/// $\mathsf{W}_B$ (jam-lean `Constants.Cmaxbundlesize`).
pub const MAX_BUNDLE_SIZE: u32 = 13904950;
/// $\mathsf{W}_G \cdot \lceil \mathsf{W}_P / \mathsf{W}_E \rceil$ (jam-lean `Constants.Csegmentfootprint`).
/// `u128` because it multiplies a `u64` import count in the `Nat` sum $\sum (z + i \cdot \mathsf{W}_F)$.
pub const SEGMENT_FOOTPRINT: u128 = 4488;

/// $L(d_l)$: the length of a successful output, 0 for an error.
/// `u128` because these lengths are summed below, and jam-lean's `Nat` sum of `usize`-many
/// `usize` lengths can exceed $2^{64}$.
pub fn result_size(r: &WorkResult) -> u128 {
    match r {
        WorkResult::Ok(o) => o.len() as u128,
        WorkResult::Err(_) => 0,
    }
}

/// $\sum L(d_l)$ over the digests. `u128`: the `Nat` sum of up to $2^{64}$ lengths, each below
/// $2^{64}$, can exceed $2^{64}$ but not $2^{128}$.
fn results_size(ds: &[WorkDigest]) -> u128 {
    let mut s: u128 = 0;
    let mut j = 0;
    while j < ds.len() {
        s += result_size(&ds[j].result);
        j += 1;
    }
    s
}

/// The six sums over the digests that `checkReportLoad` bounds: $\sum u$, $\sum i$, $\sum e$, $\sum x$,
/// $\sum (z + i \cdot \mathsf{W}_F)$, and $\sum g$ (the gas limits, for `checkGuarantees`).
/// Each is `u128`: every term is below $2^{77}$ (a `u64` field, or $z + i \cdot 4488$ with `u64`
/// fields), so jam-lean's `Nat` sum can exceed $2^{64}$. Every caller runs after `check_report_shape`
/// has bounded the digest count by `max_package_items` (a `u32`), so the sums stay below $2^{109}$.
pub struct Sums {
    pub gas_used: u128,
    pub imports: u128,
    pub exports: u128,
    pub xts: u128,
    pub input: u128,
    pub gas_limit: u128,
}

pub fn sums(ds: &[WorkDigest]) -> Sums {
    let mut s = Sums { gas_used: 0, imports: 0, exports: 0, xts: 0, input: 0, gas_limit: 0 };
    let mut j = 0;
    while j < ds.len() {
        let d = &ds[j];
        s.gas_used += d.gas_used as u128;
        s.imports += d.import_count as u128;
        s.exports += d.export_count as u128;
        s.xts += d.extrinsic_count as u128;
        s.input += d.extrinsic_size as u128 + d.import_count as u128 * SEGMENT_FOOTPRINT;
        s.gas_limit += d.gas_limit as u128;
        j += 1;
    }
    s
}

/// The conditions on a work report alone (jam-lean `checkReportShape`).
pub fn check_report_shape(params: &Params, r: &WorkReport) -> Result<(), ReportsError> {
    let n = r.digests.len();
    if !(1 <= n && n <= params.max_package_items as usize) {
        return Err(ReportsError::MissingWorkResults);
    }
    // `u128`: the `Nat` sum of two `usize` lengths can exceed $2^{64}$.
    let deps = r.segment_root_lookup.as_slice().len() as u128 + r.context.prerequisites.as_slice().len() as u128;
    if deps > params.max_report_deps as u128 {
        return Err(ReportsError::TooManyDependencies);
    }
    // `u128`: the trace length plus the `Nat` sum of output lengths can exceed $2^{64}$.
    if r.auth_trace.len() as u128 + results_size(&r.digests) > params.max_report_var_size as u128 {
        return Err(ReportsError::WorkReportTooBig);
    }
    Ok(())
}

/// The work-package limits on a work report (jam-lean `checkReportLoad`), in the paper's order.
pub fn check_report_load(params: &Params, r: &WorkReport) -> Result<(), ReportsError> {
    let s = sums(&r.digests);
    if s.gas_used > params.package_ref_gas as u128 {
        return Err(ReportsError::RefineLoadTooHigh);
    }
    if s.imports > params.max_package_imports as u128 {
        return Err(ReportsError::RefineLoadTooHigh);
    }
    // `u128`: compared with the `u128` sum of export counts.
    if r.spec.segment_count as u128 != s.exports {
        return Err(ReportsError::BadExportsCount);
    }
    if s.exports > params.max_package_exports as u128 {
        return Err(ReportsError::RefineLoadTooHigh);
    }
    if s.xts > params.max_package_xts as u128 {
        return Err(ReportsError::RefineLoadTooHigh);
    }
    if s.input > params.max_input_size as u128 {
        return Err(ReportsError::RefineLoadTooHigh);
    }
    if r.spec.bundle_length > MAX_BUNDLE_SIZE {
        return Err(ReportsError::BundleTooBig);
    }
    if r.auth_gas_used > params.package_auth_gas {
        return Err(ReportsError::AuthGasTooHigh);
    }
    Ok(())
}

fn hash_eq(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut i = 0;
    while i < 32 {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// The anchor condition (jam-lean `checkAnchor`): some recent block has the anchor's header hash;
/// among those, one with its state root, one with its accumulation root, one with all three and its
/// slot; the first that fails names the error.
pub fn check_anchor(recent: &[RecentBlock], x: &RefineContext) -> Result<(), ReportsError> {
    let mut found = false;
    let mut state = false;
    let mut acc = false;
    let mut all = false;
    let mut j = 0;
    while j < recent.len() {
        let (f, s, a, l) = anchor_flags(&recent[j], x);
        found = found || f;
        state = state || s;
        acc = acc || a;
        all = all || l;
        j += 1;
    }
    if !found {
        return Err(ReportsError::AnchorNotRecent);
    }
    if !state {
        return Err(ReportsError::BadStateRoot);
    }
    if !acc {
        return Err(ReportsError::BadBeefyMmrRoot);
    }
    if !all {
        return Err(ReportsError::BadAnchorSlot);
    }
    Ok(())
}

/// For one recent block: its header hash is the anchor's, and (if so) its state root, its
/// accumulation root, and all three with its slot match.
fn anchor_flags(y: &RecentBlock, x: &RefineContext) -> (bool, bool, bool, bool) {
    if !hash_eq(&y.header_hash, &x.anchor_hash) {
        return (false, false, false, false);
    }
    let s = hash_eq(&y.state_root, &x.anchor_state_root);
    let a = hash_eq(&y.acc_root, &x.anchor_acc_out_log);
    let slot = y.slot == x.anchor_slot;
    (true, s, a, s && a && slot)
}
