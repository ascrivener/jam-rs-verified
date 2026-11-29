//! The activity statistics of the Gray Paper v0.8.1, §13: per-validator, per-core and per-service
//! records, written in the subset of Rust that Aeneas translates. Each function is proved equal to
//! its jam-lean definition (`JAM/Statistics.lean`) in `lean/Refines/JamStatistics.lean`.
//!
//! jam-lean's counters are natural numbers; the Rust keeps them as `u64` and adds with
//! `checked_add`. Each function returns `None` exactly when some field of jam-lean's result is
//! $2^{64}$ or more, and otherwise jam-lean's result.
//!
//! Style: no `unsafe`, plain `while` loops, no iterator chains.

#![forbid(unsafe_code)]

use jam_codec::{Hash, HashSet, WorkDigest, WorkReport};
use jam_collections::{SortedMap, SortedSet};
use jam_work::AccStat;

/// `opt!(e)`: the value of `Some(x) = e`, or return `None`. (The `?` operator goes through
/// `core::ops::Try`, which Aeneas does not model for `Option`.)
macro_rules! opt {
    ($e:expr) => {
        match $e {
            Some(x) => x,
            None => return None,
        }
    };
}

/// A validator's record (GP eq. `activityspec`): blocks $b$, tickets $t$, preimages $p$,
/// preimage octets $d$, guarantees $g$ and assurances $a$.
#[derive(Clone, Copy, Default)]
#[cfg_attr(test, derive(PartialEq, Debug))]
pub struct ValidatorRecord {
    pub blocks: u64,
    pub tickets: u64,
    pub preimages: u64,
    pub preimages_size: u64,
    pub guarantees: u64,
    pub assurances: u64,
}

/// A core's record (GP §13.2): DA load $d$, popularity $p$, imports $i$, extrinsic count $x$,
/// extrinsic size $z$, exports $e$, bundle length $l$ and refine gas $u$.
#[derive(Clone, Copy, Default)]
#[cfg_attr(test, derive(PartialEq, Debug))]
pub struct CoreRecord {
    pub da_load: u64,
    pub popularity: u64,
    pub imports: u64,
    pub xt_count: u64,
    pub xt_size: u64,
    pub exports: u64,
    pub bundle_len: u64,
    pub gas_used: u64,
}

/// One pair $(s, \mathbf{d})$ of the preimages extrinsic $\mathbf{E}_P$.
pub struct Preimage {
    pub requester: u32,
    pub blob: Vec<u8>,
}

/// $x + y$, or `None` past $2^{64} - 1$.
pub fn add(x: u64, y: u64) -> Option<u64> {
    x.checked_add(y)
}

/// Whether two hashes are equal, octet by octet.
pub fn hash_eq(a: &Hash, b: &Hash) -> bool {
    let mut i = 0;
    while i < 32 {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether `h` is in `s`.
pub fn contains_hash(s: &[Hash], h: &Hash) -> bool {
    let mut i = 0;
    while i < s.len() {
        if hash_eq(&s[i], h) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether some assurance in `assurers` is by validator `v`.
pub fn assured_by(assurers: &[u16], v: usize) -> bool {
    let mut i = 0;
    while i < assurers.len() {
        if assurers[i] as usize == v {
            return true;
        }
        i += 1;
    }
    false
}

/// $\sum_{\mathbf{p} \in \mathbf{E}_P} |\mathbf{p}_d|$.
pub fn preimages_size(ps: &[Preimage]) -> Option<u64> {
    let mut s: u64 = 0;
    let mut i = 0;
    while i < ps.len() {
        s = opt!(add(s, ps[i].blob.len() as u64));
        i += 1;
    }
    Some(s)
}

/// $\pi_V^\dagger$'s entry for validator `v`: its assurance credited if it assured.
pub fn dagger_one(r: &ValidatorRecord, v: usize, assurers: &[u16]) -> Option<ValidatorRecord> {
    let a = if assured_by(assurers, v) { 1 } else { 0 };
    Some(ValidatorRecord { assurances: opt!(add(r.assurances, a)), ..*r })
}

/// $\pi_V^\dagger$ for every validator of `curr`.
pub fn dagger_all(curr: &[ValidatorRecord], assurers: &[u16]) -> Option<Vec<ValidatorRecord>> {
    let mut out: Vec<ValidatorRecord> = Vec::new();
    let mut v = 0;
    while v < curr.len() {
        out.push(opt!(dagger_one(&curr[v], v, assurers)));
        v += 1;
    }
    Some(out)
}

/// $\pi'_V[v]$ from its $\pi_V^\ddagger$ entry: the author's block, tickets, preimages and preimage
/// octets, and a guarantee if $(\kappa'_v)_e \in \mathbf{G}$, i.e. if `active_ed[v]` is in
/// `reporters`. `author` is $\mathbf{H}_I$, `ticket_count` is $|\mathbf{E}_T|$ and `preimages` is
/// $\mathbf{E}_P$. `v` is below $|\kappa'|$ = `active_ed.len()`.
pub fn credit(
    r: &ValidatorRecord,
    v: usize,
    author: u16,
    ticket_count: u64,
    preimages: &[Preimage],
    active_ed: &[Hash],
    reporters: &[Hash],
) -> Option<ValidatorRecord> {
    let mut out = *r;
    if v == author as usize {
        out.blocks = opt!(add(r.blocks, 1));
        out.tickets = opt!(add(r.tickets, ticket_count));
        out.preimages = opt!(add(r.preimages, preimages.len() as u64));
        out.preimages_size = opt!(add(r.preimages_size, opt!(preimages_size(preimages))));
    }
    if contains_hash(reporters, &active_ed[v]) {
        out.guarantees = opt!(add(r.guarantees, 1));
    }
    Some(out)
}

/// $\pi_V^\ddagger[v]$: within an epoch, $\pi_V^\dagger[v]$ (zero past the end of `curr`); on an
/// epoch change, zero.
pub fn ddagger(same_epoch: bool, curr: &[ValidatorRecord], v: usize, assurers: &[u16]) -> Option<ValidatorRecord> {
    if same_epoch && v < curr.len() {
        dagger_one(&curr[v], v, assurers)
    } else {
        Some(ValidatorRecord::default())
    }
}

/// Whether slots `a` and `b` are in the same epoch of `e` slots ($\lfloor a/e \rfloor = \lfloor b/e \rfloor$,
/// with division by 0 giving 0, as on jam-lean's naturals).
pub fn same_epoch(e: u32, a: u32, b: u32) -> bool {
    if e == 0 {
        return true;
    }
    a / e == b / e
}

/// The validator update $(\pi_V, \pi_L) \mapsto (\pi'_V, \pi'_L)$ (GP §13.1), for epochs of
/// `epoch_len` slots. Within an epoch, $\pi'_L = \pi_L$ and $\pi'_V[v]$ is `credit` of
/// $\pi_V^\dagger[v]$ (an absent entry reads as zero); on an epoch change $\pi'_L = \pi_V^\dagger$
/// and $\pi'_V[v]$ is `credit` of a zero record. $|\pi'_V| = |\kappa'|$.
///
/// Refines `JAM.validatorStats params curr last i` with `params.epochLen = epoch_len`; `None`
/// exactly when a field of jam-lean's result is $2^{64}$ or more.
pub fn validator_stats(
    epoch_len: u32,
    curr: &[ValidatorRecord],
    last: &[ValidatorRecord],
    prior_slot: u32,
    slot: u32,
    assurers: &[u16],
    author: u16,
    ticket_count: u64,
    preimages: &[Preimage],
    active_ed: &[Hash],
    reporters: &HashSet,
) -> Option<(Vec<ValidatorRecord>, Vec<ValidatorRecord>)> {
    let g = reporters.as_slice();
    let same_epoch = same_epoch(epoch_len, prior_slot, slot);
    let mut next: Vec<ValidatorRecord> = Vec::new();
    let mut v = 0;
    while v < active_ed.len() {
        let base = opt!(ddagger(same_epoch, curr, v, assurers));
        next.push(opt!(credit(&base, v, author, ticket_count, preimages, active_ed, g)));
        v += 1;
    }
    let last2 = if same_epoch { last.to_vec() } else { opt!(dagger_all(curr, assurers)) };
    Some((next, last2))
}

/// The componentwise sum $\sum (\mathbf{d}_u, \mathbf{d}_i, \mathbf{d}_x, \mathbf{d}_z,
/// \mathbf{d}_e)$ over a set of work digests (GP §13.2). The count $\sum 1$ is not kept here: $\pi'_C$
/// does not hold it, so forming it could fail where jam-lean's result fits.
#[derive(Clone, Copy, Default)]
#[cfg_attr(test, derive(PartialEq, Debug))]
pub struct DigestTotals {
    pub gas_used: u64,
    pub imports: u64,
    pub xt_count: u64,
    pub xt_size: u64,
    pub exports: u64,
}

/// `t` plus one digest's figures.
pub fn add_digest(t: &DigestTotals, d: &jam_codec::WorkDigest) -> Option<DigestTotals> {
    Some(DigestTotals {
        gas_used: opt!(add(t.gas_used, d.gas_used)),
        imports: opt!(add(t.imports, d.import_count)),
        xt_count: opt!(add(t.xt_count, d.extrinsic_count)),
        xt_size: opt!(add(t.xt_size, d.extrinsic_size)),
        exports: opt!(add(t.exports, d.export_count)),
    })
}

/// `t` plus the figures of each digest in `ds`.
pub fn add_digests(t: &DigestTotals, ds: &[jam_codec::WorkDigest]) -> Option<DigestTotals> {
    let mut acc = *t;
    let mut k = 0;
    while k < ds.len() {
        acc = opt!(add_digest(&acc, &ds[k]));
        k += 1;
    }
    Some(acc)
}

/// $R(c)$ and $L(c)$ (GP §13.2): the digest totals and the bundle lengths of the incoming reports
/// on core `c`.
pub fn incoming_totals(incoming: &[WorkReport], c: usize) -> Option<(DigestTotals, u64)> {
    let mut t = DigestTotals::default();
    let mut l: u64 = 0;
    let mut i = 0;
    while i < incoming.len() {
        let r = &incoming[i];
        if r.core as usize == c {
            t = opt!(add_digests(&t, &r.digests));
            l = opt!(add(l, r.spec.bundle_length as u64));
        }
        i += 1;
    }
    Some((t, l))
}

/// $\mathsf{W}_G$, the segment size in octets.
pub const SEGMENT_SIZE: u64 = 4104;

/// $D(c) = \sum_{r \in \mathbf{R}, r_c = c} (r_s)_l + \mathsf{W}_G \lceil (r_s)_n \cdot 65/64 \rceil$
/// (GP §13.2).
pub fn da_load(available: &[WorkReport], c: usize) -> Option<u64> {
    let mut d: u64 = 0;
    let mut i = 0;
    while i < available.len() {
        let r = &available[i];
        if r.core as usize == c {
            // n ≤ 2^16, so n · 65 + 63 and W_G · ⌈·⌉ stay far below 2^64.
            let n = r.spec.segment_count as u64;
            let x = r.spec.bundle_length as u64 + SEGMENT_SIZE * ((n * 65 + 63) / 64);
            d = opt!(add(d, x));
        }
        i += 1;
    }
    Some(d)
}

/// $\sum_{a \in \mathbf{E}_A} a_f[c]$: the assurances whose bitfield marks core `c` (a missing bit
/// reads as unset).
pub fn popularity(bitfields: &[Vec<bool>], c: usize) -> Option<u64> {
    let mut p: u64 = 0;
    let mut i = 0;
    while i < bitfields.len() {
        if c < bitfields[i].len() && bitfields[i][c] {
            p = opt!(add(p, 1));
        }
        i += 1;
    }
    Some(p)
}

/// $\pi'_C$ (GP §13.2) for `core_count` cores, from the incoming reports $\mathbf{I}$, the newly
/// available reports $\mathbf{R}$ and the assurances' bitfields.
///
/// Refines `JAM.coreStats params incoming available bitfields` with
/// `params.coreCount = core_count`; `None` exactly when a field of jam-lean's result is $2^{64}$
/// or more.
pub fn core_stats(
    core_count: usize,
    incoming: &[WorkReport],
    available: &[WorkReport],
    bitfields: &[Vec<bool>],
) -> Option<Vec<CoreRecord>> {
    let mut out: Vec<CoreRecord> = Vec::new();
    let mut c = 0;
    while c < core_count {
        let (t, l) = opt!(incoming_totals(incoming, c));
        out.push(CoreRecord {
            da_load: opt!(da_load(available, c)),
            popularity: opt!(popularity(bitfields, c)),
            imports: t.imports,
            xt_count: t.xt_count,
            xt_size: t.xt_size,
            exports: t.exports,
            bundle_len: l,
            gas_used: t.gas_used,
        });
        c += 1;
    }
    Some(out)
}

/// A service's record (GP §13.2): provision $p = (\text{count}, \text{size})$, refinement
/// $r = (\text{count}, \text{gas})$, imports $i$, extrinsic count $x$, extrinsic size $z$, exports
/// $e$, and accumulation $a = (\text{count}, \text{transfers}, \text{gas})$.
#[derive(Clone, Copy, Default)]
#[cfg_attr(test, derive(PartialEq, Debug))]
pub struct ServiceRecord {
    pub provided_count: u64,
    pub provided_size: u64,
    pub refinement_count: u64,
    pub refinement_gas: u64,
    pub imports: u64,
    pub xt_count: u64,
    pub xt_size: u64,
    pub exports: u64,
    pub acc_count: u64,
    pub acc_transfers: u64,
    pub acc_gas: u64,
}

/// Adds each digest of `ds` for service `s` to the count `n` and the totals `t`.
pub fn add_service_digests(n: u64, t: &DigestTotals, ds: &[WorkDigest], s: u32) -> Option<(u64, DigestTotals)> {
    let mut n = n;
    let mut t = *t;
    let mut k = 0;
    while k < ds.len() {
        if ds[k].service == s {
            n = opt!(add(n, 1));
            t = opt!(add_digest(&t, &ds[k]));
        }
        k += 1;
    }
    Some((n, t))
}

/// $R(s)$ (GP §13.2): the number and the totals of the incoming reports' digests for service `s`.
pub fn service_digests(incoming: &[WorkReport], s: u32) -> Option<(u64, DigestTotals)> {
    let mut n: u64 = 0;
    let mut t = DigestTotals::default();
    let mut i = 0;
    while i < incoming.len() {
        let (n2, t2) = opt!(add_service_digests(n, &t, &incoming[i].digests, s));
        n = n2;
        t = t2;
        i += 1;
    }
    Some((n, t))
}

/// $\sum_{\mathbf{p} \in \mathbf{E}_P, \mathbf{p}_s = s} (1, |\mathbf{p}_d|)$.
pub fn provision(preimages: &[Preimage], s: u32) -> Option<(u64, u64)> {
    let mut c: u64 = 0;
    let mut z: u64 = 0;
    let mut i = 0;
    while i < preimages.len() {
        if preimages[i].requester == s {
            c = opt!(add(c, 1));
            z = opt!(add(z, preimages[i].blob.len() as u64));
        }
        i += 1;
    }
    Some((c, z))
}

/// $\mathbf{S}[s]$: the first accumulation entry for service `s`, or zeros (jam-lean `lookup`).
pub fn acc_of(acc: &[AccStat], s: u32) -> (u64, u64, u64) {
    let mut i = 0;
    while i < acc.len() {
        if acc[i].service == s {
            return (acc[i].count as u64, acc[i].transfers as u64, acc[i].gas);
        }
        i += 1;
    }
    (0, 0, 0)
}

/// Service `s`'s record.
pub fn service_record(incoming: &[WorkReport], preimages: &[Preimage], acc: &[AccStat], s: u32) -> Option<ServiceRecord> {
    let (pc, pz) = opt!(provision(preimages, s));
    let (n, t) = opt!(service_digests(incoming, s));
    let (an, atr, ag) = acc_of(acc, s);
    Some(ServiceRecord {
        provided_count: pc,
        provided_size: pz,
        refinement_count: n,
        refinement_gas: t.gas_used,
        imports: t.imports,
        xt_count: t.xt_count,
        xt_size: t.xt_size,
        exports: t.exports,
        acc_count: an,
        acc_transfers: atr,
        acc_gas: ag,
    })
}

/// `set` with the service of each digest of `ds`.
pub fn insert_digest_services(set: SortedSet<u32>, ds: &[WorkDigest]) -> SortedSet<u32> {
    let mut set = set;
    let mut k = 0;
    while k < ds.len() {
        set.insert(ds[k].service);
        k += 1;
    }
    set
}

/// $\mathbf{s} = \mathbf{s}^R \cup \mathbf{s}^P \cup \mathcal{K}(\mathbf{S})$: the services with a record.
pub fn active_services(incoming: &[WorkReport], preimages: &[Preimage], acc: &[AccStat]) -> SortedSet<u32> {
    let mut set: SortedSet<u32> = SortedSet::empty();
    let mut i = 0;
    while i < incoming.len() {
        set = insert_digest_services(set, &incoming[i].digests);
        i += 1;
    }
    let mut j = 0;
    while j < preimages.len() {
        set.insert(preimages[j].requester);
        j += 1;
    }
    let mut k = 0;
    while k < acc.len() {
        set.insert(acc[k].service);
        k += 1;
    }
    set
}

/// $\pi'_S$ (GP v0.8.1 §13.2) from the incoming reports $\mathbf{I}$, the preimages extrinsic
/// $\mathbf{E}_P$ and the accumulation statistics $\mathbf{S}$.
///
/// Refines `JAM.serviceStats incoming preimages acc`; `None` exactly when a field of jam-lean's
/// result is $2^{64}$ or more.
pub fn service_stats(incoming: &[WorkReport], preimages: &[Preimage], acc: &[AccStat]) -> Option<SortedMap<u32, ServiceRecord>> {
    let act = active_services(incoming, preimages, acc);
    let keys = act.as_slice();
    let mut m: SortedMap<u32, ServiceRecord> = SortedMap::empty();
    let mut i = 0;
    while i < keys.len() {
        let r = opt!(service_record(incoming, preimages, acc, keys[i]));
        m.insert(keys[i], r);
        i += 1;
    }
    Some(m)
}

#[cfg(test)]
mod tests;
