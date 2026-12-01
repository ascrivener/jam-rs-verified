//! The ready queue of accumulation (GP v0.8.1 §12.1), as jam-lean's `JAM/Accumulation.lean`
//! defines it: the edit $E$ (`edit_queue`), the package set $P$ (`pkgs`), the dependency entry $D$
//! (`deps`) and the accumulation order $Q$ (`ready_order`). Proved equal to jam-lean in
//! `lean/Refines/JamAccumulate/Queue.lean`.
//!
//! Hash sets are `jam_codec::HashSet`, strictly ascending; every set built here goes through
//! `HashSet::from_sorted`, whose `None` branch the proofs show unreachable. Reports are cloned field
//! by field (`clone_report`): the queue is read through shared references.

use crate::accumulation::ReadyEntry;
use jam_codec::{
    AvailabilitySpec, Hash, HashDict, HashPair, HashSet, RefineContext, WorkDigest, WorkError,
    WorkReport, WorkResult,
};

/// `a < b` in lexicographic order.
pub fn hash_lt(a: &Hash, b: &Hash) -> bool {
    let mut i: usize = 0;
    while i < 32 {
        if a[i] != b[i] {
            return a[i] < b[i];
        }
        i += 1;
    }
    false
}

/// `a = b`.
pub fn hash_eq(a: &Hash, b: &Hash) -> bool {
    let mut i: usize = 0;
    while i < 32 {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// $h \in s$ for a slice of hashes.
pub fn contains(s: &[Hash], h: &Hash) -> bool {
    let mut i: usize = 0;
    while i < s.len() {
        if hash_eq(&s[i], h) {
            return true;
        }
        i += 1;
    }
    false
}

/// The elements of a strictly ascending slice with `h` inserted in order (unchanged if present).
pub fn insert_sorted(s: &[Hash], h: &Hash) -> Vec<Hash> {
    let mut out: Vec<Hash> = Vec::new();
    let mut i: usize = 0;
    while i < s.len() && hash_lt(&s[i], h) {
        out.push(s[i]);
        i += 1;
    }
    if !(i < s.len() && hash_eq(&s[i], h)) {
        out.push(*h);
    }
    while i < s.len() {
        out.push(s[i]);
        i += 1;
    }
    out
}

/// The set of a strictly ascending vector (`HashSet::from_sorted`; the `None` branch is unreachable
/// for the vectors built here).
pub fn set_of(v: Vec<Hash>) -> HashSet {
    match HashSet::from_sorted(v) {
        Some(s) => s,
        None => HashSet::empty(),
    }
}

/// A copy of a set.
pub fn clone_set(s: &HashSet) -> HashSet {
    let mut v: Vec<Hash> = Vec::new();
    v.extend_from_slice(s.as_slice());
    set_of(v)
}

/// $a \setminus b$.
pub fn set_diff(a: &HashSet, b: &HashSet) -> HashSet {
    let xs = a.as_slice();
    let mut out: Vec<Hash> = Vec::new();
    let mut i: usize = 0;
    while i < xs.len() {
        if !contains(b.as_slice(), &xs[i]) {
            out.push(xs[i]);
        }
        i += 1;
    }
    set_of(out)
}

/// $a \cup \{k : (k, \_) \in d\}$: the set with a dictionary's keys inserted.
pub fn set_insert_keys(a: &HashSet, d: &[HashPair]) -> HashSet {
    let mut v: Vec<Hash> = Vec::new();
    v.extend_from_slice(a.as_slice());
    let mut i: usize = 0;
    while i < d.len() {
        v = insert_sorted(&v, &d[i].key);
        i += 1;
    }
    set_of(v)
}

/// A copy of a dictionary.
pub fn clone_dict(d: &HashDict) -> HashDict {
    let xs = d.as_slice();
    let mut v: Vec<HashPair> = Vec::new();
    let mut i: usize = 0;
    while i < xs.len() {
        v.push(HashPair { key: xs[i].key, value: xs[i].value });
        i += 1;
    }
    match HashDict::from_sorted(v) {
        Some(d) => d,
        None => HashDict::empty(),
    }
}

/// A copy of an octet sequence.
pub fn clone_bytes(b: &[u8]) -> Vec<u8> {
    let mut v: Vec<u8> = Vec::new();
    v.extend_from_slice(b);
    v
}

/// A copy of a work result.
pub fn clone_result(r: &WorkResult) -> WorkResult {
    match r {
        WorkResult::Ok(o) => WorkResult::Ok(clone_bytes(o)),
        WorkResult::Err(WorkError::OutOfGas) => WorkResult::Err(WorkError::OutOfGas),
        WorkResult::Err(WorkError::Panic) => WorkResult::Err(WorkError::Panic),
        WorkResult::Err(WorkError::BadExports) => WorkResult::Err(WorkError::BadExports),
        WorkResult::Err(WorkError::Oversize) => WorkResult::Err(WorkError::Oversize),
        WorkResult::Err(WorkError::Bad) => WorkResult::Err(WorkError::Bad),
        WorkResult::Err(WorkError::Big) => WorkResult::Err(WorkError::Big),
    }
}

/// A copy of a work digest.
pub fn clone_digest(d: &WorkDigest) -> WorkDigest {
    WorkDigest {
        service: d.service,
        code_hash: d.code_hash,
        payload_hash: d.payload_hash,
        gas_limit: d.gas_limit,
        result: clone_result(&d.result),
        gas_used: d.gas_used,
        import_count: d.import_count,
        extrinsic_count: d.extrinsic_count,
        extrinsic_size: d.extrinsic_size,
        export_count: d.export_count,
    }
}

/// A copy of a work report, field by field.
pub fn clone_report(r: &WorkReport) -> WorkReport {
    let mut digests: Vec<WorkDigest> = Vec::new();
    let mut i: usize = 0;
    while i < r.digests.len() {
        digests.push(clone_digest(&r.digests[i]));
        i += 1;
    }
    WorkReport {
        spec: AvailabilitySpec {
            package_hash: r.spec.package_hash,
            bundle_length: r.spec.bundle_length,
            erasure_root: r.spec.erasure_root,
            erasure_shards: r.spec.erasure_shards,
            segment_root: r.spec.segment_root,
            segment_count: r.spec.segment_count,
        },
        context: RefineContext {
            anchor_hash: r.context.anchor_hash,
            anchor_slot: r.context.anchor_slot,
            anchor_state_root: r.context.anchor_state_root,
            anchor_acc_out_log: r.context.anchor_acc_out_log,
            lookup_anchor_hash: r.context.lookup_anchor_hash,
            lookup_anchor_slot: r.context.lookup_anchor_slot,
            lookup_anchor_state_root: r.context.lookup_anchor_state_root,
            prerequisites: clone_set(&r.context.prerequisites),
        },
        core: r.core,
        authorizer_hash: r.authorizer_hash,
        auth_gas_used: r.auth_gas_used,
        auth_trace: clone_bytes(&r.auth_trace),
        segment_root_lookup: clone_dict(&r.segment_root_lookup),
        digests,
    }
}

/// One entry of $E(\mathbf{r}, \mathbf{x})$: `None` if its package is in $\mathbf{x}$, otherwise the entry
/// with $\mathbf{x}$ removed from its dependencies.
pub fn edit_entry(e: &ReadyEntry, x: &HashSet) -> Option<ReadyEntry> {
    if contains(x.as_slice(), &e.report.spec.package_hash) {
        None
    } else {
        Some(ReadyEntry { report: clone_report(&e.report), deps: set_diff(&e.deps, x) })
    }
}

/// $E(\mathbf{r}, \mathbf{x})$: drop the entries whose package is in $\mathbf{x}$ and remove $\mathbf{x}$
/// from the remaining dependencies.
///
/// Refines `JAM.editQueue`.
pub fn edit_queue(r: &[ReadyEntry], x: &HashSet) -> Vec<ReadyEntry> {
    let mut out: Vec<ReadyEntry> = Vec::new();
    let mut i: usize = 0;
    while i < r.len() {
        match edit_entry(&r[i], x) {
            Some(e) => out.push(e),
            None => {}
        }
        i += 1;
    }
    out
}

/// $P(\mathbf{r})$: the package hashes of the reports, as a set.
///
/// Refines `JAM.pkgs`.
pub fn pkgs(r: &[WorkReport]) -> HashSet {
    let mut v: Vec<Hash> = Vec::new();
    let mut i: usize = 0;
    while i < r.len() {
        v = insert_sorted(&v, &r[i].spec.package_hash);
        i += 1;
    }
    set_of(v)
}

/// $D(r)$: the report with its prerequisites and segment-root lookup keys.
///
/// Refines `JAM.deps`.
pub fn deps(r: &WorkReport) -> ReadyEntry {
    ReadyEntry {
        report: clone_report(r),
        deps: set_insert_keys(&r.context.prerequisites, r.segment_root_lookup.as_slice()),
    }
}

/// The entry's report if its dependencies are all met.
pub fn ready_entry(e: &ReadyEntry) -> Option<WorkReport> {
    if e.deps.as_slice().is_empty() {
        Some(clone_report(&e.report))
    } else {
        None
    }
}

/// The reports of a queue whose dependencies are all met (jam-lean `Spec.Acc.ready`).
pub fn ready(r: &[ReadyEntry]) -> Vec<WorkReport> {
    let mut out: Vec<WorkReport> = Vec::new();
    let mut i: usize = 0;
    while i < r.len() {
        match ready_entry(&r[i]) {
            Some(w) => out.push(w),
            None => {}
        }
        i += 1;
    }
    out
}

/// `out` followed by clones of `g`.
fn extend_reports(out: Vec<WorkReport>, g: &[WorkReport]) -> Vec<WorkReport> {
    let mut out = out;
    let mut i: usize = 0;
    while i < g.len() {
        out.push(clone_report(&g[i]));
        i += 1;
    }
    out
}

/// `out` followed by $Q(\mathbf{q})$: the loop of `ready_order`.
fn ready_order_from(out: Vec<WorkReport>, q: Vec<ReadyEntry>) -> Vec<WorkReport> {
    let mut out = out;
    let mut q = q;
    loop {
        let g = ready(&q);
        if g.is_empty() {
            return out;
        }
        let p = pkgs(&g);
        let q2 = edit_queue(&q, &p);
        out = extend_reports(out, &g);
        q = q2;
    }
}

/// $Q(\mathbf{r})$: the ready reports, then $Q$ of the queue edited by their packages, until none is
/// ready. Each round removes at least one entry (jam-lean's `editQueue_length_lt`), so the loop
/// ends. A loop, not recursion: the number of rounds grows with the queue, which a chain of
/// dependent packages can make long, so a recursive form could overflow the stack.
///
/// Refines `JAM.readyOrder`.
pub fn ready_order(r: &[ReadyEntry]) -> Vec<WorkReport> {
    let g = ready(r);
    if g.is_empty() {
        return Vec::new();
    }
    let p = pkgs(&g);
    let q = edit_queue(r, &p);
    ready_order_from(g, q)
}

#[cfg(test)]
mod tests {
    use super::*;
    use jam_codec::{AvailabilitySpec, HashDict, RefineContext};

    fn hash(k: u32) -> Hash {
        let mut h = [0u8; 32];
        h[28..].copy_from_slice(&k.to_be_bytes());
        h
    }

    fn report(k: u32) -> WorkReport {
        WorkReport {
            spec: AvailabilitySpec {
                package_hash: hash(k),
                bundle_length: 0,
                erasure_root: [0; 32],
                erasure_shards: 0,
                segment_root: [0; 32],
                segment_count: 0,
            },
            context: RefineContext {
                anchor_hash: [0; 32],
                anchor_slot: 0,
                anchor_state_root: [0; 32],
                anchor_acc_out_log: [0; 32],
                lookup_anchor_hash: [0; 32],
                lookup_anchor_slot: 0,
                lookup_anchor_state_root: [0; 32],
                prerequisites: HashSet::empty(),
            },
            core: 0,
            authorizer_hash: [0; 32],
            auth_gas_used: 0,
            auth_trace: Vec::new(),
            segment_root_lookup: HashDict::empty(),
            digests: Vec::new(),
        }
    }

    /// Regression: a long dependency chain on a 2 MB stack. Entry k depends on the package of
    /// entry k − 1, so $Q$ takes one round per entry; a recursive `ready_order` (one frame per
    /// round) overflowed this stack.
    #[test]
    fn long_chain_on_small_stack() {
        const N: u32 = 6_000;
        let out = std::thread::Builder::new()
            .stack_size(2 * 1024 * 1024)
            .spawn(|| {
                let mut r = Vec::new();
                for k in 0..N {
                    let deps = if k == 0 { HashSet::empty() } else { HashSet::from_sorted(vec![hash(k - 1)]).unwrap() };
                    r.push(ReadyEntry { report: report(k), deps });
                }
                ready_order(&r)
            })
            .unwrap()
            .join()
            .expect("ready_order overflowed a 2 MB stack");
        assert_eq!(out.len(), N as usize);
        for (k, w) in out.iter().enumerate() {
            assert_eq!(w.spec.package_hash, hash(k as u32));
        }
    }
}
