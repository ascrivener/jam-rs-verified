//! Guarantor assignments and work-report guarantees (GP v0.8.1 §11.3–§11.5), as jam-lean's
//! `JAM.guarantees` (`JAM/Reports.lean`): the guarantees extrinsic $\mathbf{E}_G$ is checked, then
//! the posterior assignments $\rho'$, the reporters $\mathbf{G}$ and the reported packages are
//! computed.
//!
//! Errors and their order are jam-lean's (documented at `JAM.guarantees`). Cryptography is a
//! parameter: Ed25519 through [`EdVerify`], Blake2b-256 through jam-shuffle's [`Hasher`]. The
//! ancestor-set condition on lookup anchors is a parameter too ([`LookupAnchor`]), as in jam-lean.
//!
//! Arithmetic follows jam-lean's natural numbers exactly: truncated subtraction, division and
//! remainder by 0 as in `Nat`, and `u128` only for sums that can exceed $2^{64}$ (no `u64` sum of `usize`-many terms can exceed
//! $2^{128}$), with a comment at each site.
//!
//! Style: no `unsafe`, plain `while` loops, no iterator chains, no `dyn`.

use jam_account::ServiceAccount;
use jam_codec::{AvailAssignment, Encode, Guarantee, Hash, RefineContext, WorkDigest, WorkReport};
use jam_collections::{SortedMap, SortedSet};
use jam_ed25519::EdVerify;
use jam_shuffle::Hasher;
use jam_work::Params;

pub mod checks;
pub mod assign;

/// A recent block $\beta_H^\dagger$ entry (jam-lean `RecentBlock`).
pub struct RecentBlock {
    pub header_hash: Hash,
    pub state_root: Hash,
    pub acc_root: Hash,
    pub slot: u32,
    pub reported: SortedMap<Hash, Hash>,
}

/// The ancestor-set condition on a lookup anchor (GP v0.8.1 eq. 11.38), a parameter as in jam-lean
/// (`ReportsInput.lookupAnchorKnown`).
pub trait LookupAnchor {
    fn known(x: &RefineContext) -> bool;
}

/// What the transition reads besides $\rho$, $\mathbf{E}_G$ and the accounts (jam-lean `ReportsInput`).
pub struct ReportsInput {
    /// $\tau'$.
    pub slot: u32,
    /// $(\kappa'_v)_e$.
    pub active_ed: Vec<Hash>,
    /// $(\lambda'_v)_e$.
    pub previous_ed: Vec<Hash>,
    /// $\eta'_2$.
    pub entropy2: Hash,
    /// $\eta'_3$.
    pub entropy3: Hash,
    /// $\psi'_O$.
    pub offenders: SortedSet<Hash>,
    /// $\beta_H^\dagger$.
    pub recent: Vec<RecentBlock>,
    /// $\alpha$.
    pub auth_pools: Vec<Vec<Hash>>,
    /// The work-package hashes already in the pipeline.
    pub known: SortedSet<Hash>,
}

/// Why a guarantees extrinsic is invalid (jam-lean `ReportsError`, the vectors' names).
#[derive(PartialEq)]
pub enum ReportsError {
    BadCoreIndex,
    FutureReportSlot,
    ReportEpochBeforeLast,
    InsufficientGuarantees,
    OutOfOrderGuarantee,
    NotSortedOrUniqueGuarantors,
    WrongAssignment,
    CoreEngaged,
    AnchorNotRecent,
    BadServiceId,
    BadCodeHash,
    DependencyMissing,
    DuplicatePackage,
    BadStateRoot,
    BadBeefyMmrRoot,
    CoreUnauthorized,
    BadValidatorIndex,
    WorkReportGasTooHigh,
    ServiceItemGasTooLow,
    TooManyDependencies,
    SegmentRootLookupInvalid,
    BadSignature,
    WorkReportTooBig,
    BannedValidator,
    LookupAnchorNotRecent,
    MissingWorkResults,
    BadAnchorSlot,
    BadErasureShards,
    RefineLoadTooHigh,
    BadExportsCount,
    BundleTooBig,
    AuthGasTooHigh,
}

/// The posterior: $\rho'$, the reporters $\mathbf{G}$ and the reported packages.
pub struct ReportsOutput {
    pub assignments: Vec<Option<AvailAssignment>>,
    pub reporters: SortedSet<Hash>,
    pub reported: SortedMap<Hash, Hash>,
}

use assign::{assignments, nat_div, null_ed_key, prior_assignments, Assignments};
use checks::{check_anchor, check_report_load, check_report_shape, sums};

/// $\mathsf{X}_G$ = `$jam_guarantee` (the octets of "jam_guarantee").
pub const X_GUARANTEE: [u8; 13] = [106, 97, 109, 95, 103, 117, 97, 114, 97, 110, 116, 101, 101];

/// $\mathsf{X}_G \frown \mathcal{H}(\mathcal{E}(r))$: the message a guarantor signs.
pub fn guarantee_message<H: Hasher>(r: &WorkReport) -> Vec<u8> {
    let mut e: Vec<u8> = Vec::new();
    r.encode(&mut e);
    let h = H::hash256(&e);
    let mut m: Vec<u8> = Vec::new();
    m.extend_from_slice(&X_GUARANTEE);
    jam_codec::encode_hash(&h, &mut m);
    m
}

fn hash_eq(a: &Hash, b: &Hash) -> bool {
    let mut i = 0;
    while i < 32 {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// The credential's validator indices strictly increase (jam-lean `orderedUniqByNat (·.1)`).
fn credential_ordered(c: &[jam_codec::Credential]) -> bool {
    let mut j = 1;
    while j < c.len() {
        if c[j - 1].validator >= c[j].validator {
            return false;
        }
        j += 1;
    }
    true
}

/// The guarantees' cores strictly increase (jam-lean `orderedUniqByNat (·.report.core)`).
fn cores_ordered(xs: &[Guarantee]) -> bool {
    let mut j = 1;
    while j < xs.len() {
        if xs[j - 1].report.core >= xs[j].report.core {
            return false;
        }
        j += 1;
    }
    true
}

/// The signers' checks for each credential entry, in order (the `mapM` of jam-lean `checkGuarantee`).
fn check_credentials<E: EdVerify>(
    i: &ReportsInput,
    m: &Assignments,
    r: &WorkReport,
    msg: &[u8],
    c: &[jam_codec::Credential],
) -> Result<Vec<Hash>, ReportsError> {
    let mut ks: Vec<Hash> = Vec::new();
    let mut j = 0;
    while j < c.len() {
        let v = c[j].validator as usize;
        if v >= m.keys.len() {
            return Err(ReportsError::BadValidatorIndex);
        }
        let vcore = if v < m.cores.len() { m.cores[v] } else { 0 };
        if vcore != r.core as u64 {
            return Err(ReportsError::WrongAssignment);
        }
        if (r.core as usize) >= i.active_ed.len() / 3 {
            return Err(ReportsError::BadCoreIndex);
        }
        let k = m.keys[v];
        if hash_eq(&k, &null_ed_key()) {
            return Err(ReportsError::BannedValidator);
        }
        if !E::ed_verify(&k, msg, &c[j].signature) {
            return Err(ReportsError::BadSignature);
        }
        ks.push(k);
        j += 1;
    }
    Ok(ks)
}

/// The conditions on one guarantee (jam-lean `checkGuarantee`); returns the signers' keys.
/// `cur` and `prior` are $\mathbf{M}$ and $\mathbf{M}^\ast$.
pub fn check_guarantee<H: Hasher, E: EdVerify>(
    params: &Params,
    i: &ReportsInput,
    cur: &Assignments,
    prior: &Assignments,
    g: &Guarantee,
) -> Result<Vec<Hash>, ReportsError> {
    let r = &g.report;
    if (r.core as u64) >= params.core_count as u64 {
        return Err(ReportsError::BadCoreIndex);
    }
    let n = g.credential.len();
    if !(2 <= n && n <= 3) {
        return Err(ReportsError::InsufficientGuarantees);
    }
    if !credential_ordered(&g.credential) {
        return Err(ReportsError::NotSortedOrUniqueGuarantors);
    }
    if g.slot > i.slot {
        return Err(ReportsError::FutureReportSlot);
    }
    let rp = params.rotation_period as u64;
    let q = nat_div(i.slot as u64, rp);
    let qm = if q >= 1 { q - 1 } else { 0 };
    if rp * qm > g.slot as u64 {
        return Err(ReportsError::ReportEpochBeforeLast);
    }
    let m = if q == nat_div(g.slot as u64, rp) { cur } else { prior };
    let msg = guarantee_message::<H>(r);
    check_credentials::<E>(i, m, r, &msg, &g.credential)
}

/// The digest's service is in δ with $d_g \ge$ its minimum accumulation gas.
fn check_service(delta: &SortedMap<u32, ServiceAccount>, d: &WorkDigest) -> Result<(), ReportsError> {
    match delta.get(&d.service) {
        None => Err(ReportsError::BadServiceId),
        Some(a) => {
            if d.gas_limit < a.min_acc_gas {
                Err(ReportsError::ServiceItemGasTooLow)
            } else {
                Ok(())
            }
        }
    }
}

/// Each digest's service is in δ with $d_g \ge$ its minimum accumulation gas.
fn check_services(delta: &SortedMap<u32, ServiceAccount>, ds: &[WorkDigest]) -> Result<(), ReportsError> {
    let mut j = 0;
    while j < ds.len() {
        match check_service(delta, &ds[j]) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        j += 1;
    }
    Ok(())
}

/// `h` is in `pool`.
fn pool_contains(pool: &[Hash], h: &Hash) -> bool {
    let mut j = 0;
    while j < pool.len() {
        if hash_eq(&pool[j], h) {
            return true;
        }
        j += 1;
    }
    false
}

/// The authorizer pool of core `c` contains `h` (jam-lean `(i.authPools.getD c []).contains h`).
fn authorized(pools: &[Vec<Hash>], c: usize, h: &Hash) -> bool {
    if c < pools.len() {
        pool_contains(&pools[c], h)
    } else {
        false
    }
}

/// $\rho[c]$ is empty (jam-lean `(ρ.getD c none).isNone`).
fn core_free(rho: &[Option<AvailAssignment>], c: usize) -> bool {
    if c < rho.len() {
        rho[c].is_none()
    } else {
        true
    }
}

/// The first pass over $\mathbf{E}_G$ (jam-lean's first loop of `guarantees`): the per-guarantee
/// conditions; returns the reporters.
fn first_pass<H: Hasher, E: EdVerify>(
    params: &Params,
    i: &ReportsInput,
    delta: &SortedMap<u32, ServiceAccount>,
    rho: &[Option<AvailAssignment>],
    xs: &[Guarantee],
) -> Result<SortedSet<Hash>, ReportsError> {
    let cur = assignments::<H>(params, i);
    let prior = prior_assignments::<H>(params, i);
    let mut reporters: SortedSet<Hash> = SortedSet::empty();
    let mut j = 0;
    while j < xs.len() {
        let g = &xs[j];
        let r = &g.report;
        let ks = match check_guarantee::<H, E>(params, i, &cur, &prior, g) {
            Ok(ks) => ks,
            Err(e) => return Err(e),
        };
        let mut k = 0;
        while k < ks.len() {
            reporters.insert(ks[k]);
            k += 1;
        }
        match check_report_shape(params, r) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        if r.spec.erasure_shards as usize != i.active_ed.len() {
            return Err(ReportsError::BadErasureShards);
        }
        if !core_free(rho, r.core as usize) {
            return Err(ReportsError::CoreEngaged);
        }
        if !authorized(&i.auth_pools, r.core as usize, &r.authorizer_hash) {
            return Err(ReportsError::CoreUnauthorized);
        }
        match check_services(delta, &r.digests) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        // `u128`: the `Nat` sum of `u64` gas limits can exceed $2^{64}$ (see `Sums`).
        if sums(&r.digests).gas_limit > params.report_acc_gas as u128 {
            return Err(ReportsError::WorkReportGasTooHigh);
        }
        match check_report_load(params, r) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        j += 1;
    }
    Ok(reporters)
}

/// `m` maps `k` to `v`.
fn map_has_pair(m: &SortedMap<Hash, Hash>, k: &Hash, v: &Hash) -> bool {
    match m.get(k) {
        Some(w) => hash_eq(w, v),
        None => false,
    }
}

/// Some recent block reports the pair $(k, v)$.
fn recent_has_pair(recent: &[RecentBlock], k: &Hash, v: &Hash) -> bool {
    let mut j = 0;
    while j < recent.len() {
        if map_has_pair(&recent[j].reported, k, v) {
            return true;
        }
        j += 1;
    }
    false
}

/// Some recent block reports the package `k`.
fn recent_has_key(recent: &[RecentBlock], k: &Hash) -> bool {
    let mut j = 0;
    while j < recent.len() {
        if recent[j].reported.contains(k) {
            return true;
        }
        j += 1;
    }
    false
}

/// The segment-root lookup entries are each in `p` or reported recently.
fn lookups_ok(p: &SortedMap<Hash, Hash>, recent: &[RecentBlock], l: &[jam_codec::HashPair]) -> bool {
    let mut j = 0;
    while j < l.len() {
        if !(map_has_pair(p, &l[j].key, &l[j].value) || recent_has_pair(recent, &l[j].key, &l[j].value)) {
            return false;
        }
        j += 1;
    }
    true
}

/// The prerequisites are each in `p` or reported recently.
fn prerequisites_ok(p: &SortedMap<Hash, Hash>, recent: &[RecentBlock], q: &[Hash]) -> bool {
    let mut j = 0;
    while j < q.len() {
        if !(p.contains(&q[j]) || recent_has_key(recent, &q[j])) {
            return false;
        }
        j += 1;
    }
    true
}

/// The digest's code hash is its service's.
fn code_hash_ok(delta: &SortedMap<u32, ServiceAccount>, d: &WorkDigest) -> bool {
    match delta.get(&d.service) {
        None => false,
        Some(a) => hash_eq(&a.code_hash, &d.code_hash),
    }
}

/// Each digest's code hash is its service's (jam-lean's last check of `guarantees`).
fn code_hashes_ok(delta: &SortedMap<u32, ServiceAccount>, ds: &[WorkDigest]) -> bool {
    let mut j = 0;
    while j < ds.len() {
        if !code_hash_ok(delta, &ds[j]) {
            return false;
        }
        j += 1;
    }
    true
}

/// The second pass over the reports (jam-lean's second loop of `guarantees`).
fn second_pass<A: LookupAnchor>(
    params: &Params,
    i: &ReportsInput,
    delta: &SortedMap<u32, ServiceAccount>,
    p: &SortedMap<Hash, Hash>,
    xs: &[Guarantee],
) -> Result<(), ReportsError> {
    let mut j = 0;
    while j < xs.len() {
        let r = &xs[j].report;
        match check_anchor(&i.recent, &r.context) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        if (r.context.lookup_anchor_slot as u64) + (params.max_lookup_anchor_age as u64) < i.slot as u64 {
            return Err(ReportsError::LookupAnchorNotRecent);
        }
        if !A::known(&r.context) {
            return Err(ReportsError::LookupAnchorNotRecent);
        }
        if i.known.contains(&r.spec.package_hash) {
            return Err(ReportsError::DuplicatePackage);
        }
        if !lookups_ok(p, &i.recent, r.segment_root_lookup.as_slice()) {
            return Err(ReportsError::SegmentRootLookupInvalid);
        }
        if !prerequisites_ok(p, &i.recent, r.context.prerequisites.as_slice()) {
            return Err(ReportsError::DependencyMissing);
        }
        if !code_hashes_ok(delta, &r.digests) {
            return Err(ReportsError::BadCodeHash);
        }
        j += 1;
    }
    Ok(())
}

/// The reported packages $\{(r_s)_p \mapsto (r_s)_e\}$.
fn reported_packages(xs: &[Guarantee]) -> SortedMap<Hash, Hash> {
    let mut p: SortedMap<Hash, Hash> = SortedMap::empty();
    let mut j = 0;
    while j < xs.len() {
        p.insert(xs[j].report.spec.package_hash, xs[j].report.spec.segment_root);
        j += 1;
    }
    p
}

/// A placeholder guarantee, swapped in when a guarantee is moved into $\rho'$.
fn placeholder() -> Guarantee {
    Guarantee {
        report: WorkReport {
            spec: jam_codec::AvailabilitySpec {
                package_hash: [0; 32],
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
                prerequisites: jam_codec::HashSet::empty(),
            },
            core: 0,
            authorizer_hash: [0; 32],
            auth_gas_used: 0,
            auth_trace: Vec::new(),
            segment_root_lookup: jam_codec::HashDict::empty(),
            digests: Vec::new(),
        },
        slot: 0,
        credential: Vec::new(),
    }
}

/// $\rho'$: each guarantee's core takes $(g, \tau')$ (jam-lean `ρ.mapIdx` with `find?`; the cores
/// are distinct, checked by the first condition).
fn post_rho(rho: Vec<Option<AvailAssignment>>, xs: Vec<Guarantee>, slot: u32) -> Vec<Option<AvailAssignment>> {
    let mut rho = rho;
    let mut xs = xs;
    let mut j = 0;
    while j < xs.len() {
        let c = xs[j].report.core as usize;
        if c < rho.len() {
            let g = core::mem::replace(&mut xs[j], placeholder());
            rho[c] = Some(AvailAssignment { guarantee: g, time: slot });
        }
        j += 1;
    }
    rho
}

/// The guarantees transition (jam-lean `guarantees`), conditions in jam-lean's order.
pub fn guarantees<H: Hasher, E: EdVerify, A: LookupAnchor>(
    params: &Params,
    i: &ReportsInput,
    delta: &SortedMap<u32, ServiceAccount>,
    rho: Vec<Option<AvailAssignment>>,
    xs: Vec<Guarantee>,
) -> Result<ReportsOutput, ReportsError> {
    if !cores_ordered(&xs) {
        return Err(ReportsError::OutOfOrderGuarantee);
    }
    let reporters = match first_pass::<H, E>(params, i, delta, &rho, &xs) {
        Ok(r) => r,
        Err(e) => return Err(e),
    };
    let p = reported_packages(&xs);
    if p.len() != xs.len() {
        return Err(ReportsError::DuplicatePackage);
    }
    match second_pass::<A>(params, i, delta, &p, &xs) {
        Ok(()) => {}
        Err(e) => return Err(e),
    }
    let assignments = post_rho(rho, xs, i.slot);
    Ok(ReportsOutput { assignments, reporters, reported: p })
}
