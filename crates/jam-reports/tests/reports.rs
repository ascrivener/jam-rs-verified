//! The guarantees transition with stub crypto (the logic only; crypto is a parameter): a valid
//! baseline, then one test per error that only that check catches, and the outputs.

use jam_account::ServiceAccount;
use jam_codec::*;
use jam_collections::{SortedMap, SortedSet};
use jam_reports::assign::assignments;
use jam_reports::*;
use jam_work::Params;

/// A stand-in hash: the first 32 octets of the input, zero-padded.
struct StubHash;
impl jam_hash::Blake2b256 for StubHash {
    fn hash256(m: &[u8]) -> [u8; 32] {
        let mut h = [0u8; 32];
        for i in 0..32.min(m.len()) {
            h[i] = m[i];
        }
        h
    }
}

/// A stand-in signature check: valid iff the signature's first octet equals the key's.
struct StubEd;
impl jam_ed25519::EdVerify for StubEd {
    fn ed_verify(key: &[u8], _msg: &[u8], sig: &[u8]) -> bool {
        sig[0] == key[0]
    }
}

#[derive(Default)]
struct Yes;
impl LookupAnchor for Yes {
    fn known(&self, _: &RefineContext) -> bool {
        true
    }
}
#[derive(Default)]
struct No;
impl LookupAnchor for No {
    fn known(&self, _: &RefineContext) -> bool {
        false
    }
}

fn params() -> Params {
    Params {
        item_deposit: 0, byte_deposit: 0, base_deposit: 0, core_count: 2, expunge_period: 0,
        epoch_len: 12, report_acc_gas: 1000, package_auth_gas: 1000, package_ref_gas: 1000,
        block_acc_gas: 0, recent_history_len: 0, max_package_items: 4, max_report_deps: 8,
        max_block_tickets: 0, max_lookup_anchor_age: 20, auth_pool_size: 0, slot_seconds: 0,
        auth_queue_size: 0, rotation_period: 4, max_package_xts: 10, assurance_timeout: 0,
        max_auth_code_size: 0, max_input_size: 100000, max_service_code_size: 0,
        max_package_imports: 10, max_report_var_size: 1000, memo_size: 0, max_package_exports: 10,
        epoch_tail_start: 0,
    }
}

fn account(code: u8) -> ServiceAccount {
    ServiceAccount {
        entries: SortedMap::empty(), preimages: SortedMap::empty(), items: 0, octets: 0, gratis: 0,
        code_hash: [code; 32], balance: 0, supervisor: 0, supervisor_created: 0,
        supervisor_balance: 0, min_acc_gas: 10, min_memo_gas: 0, created: 0, last_acc: 0, parent: 0,
    }
}

fn delta() -> SortedMap<u32, ServiceAccount> {
    let mut d = SortedMap::empty();
    d.insert(7, account(7));
    d
}

/// 6 validators with keys [v+1; 32]; slot 10; one recent block (the anchor); pools hold [5; 32].
fn input(n: usize) -> ReportsInput {
    let keys: Vec<Hash> = (0..n).map(|v| [v as u8 + 1; 32]).collect();
    ReportsInput {
        slot: 10,
        active_ed: keys.clone(),
        previous_ed: keys,
        entropy2: [3; 32],
        entropy3: [4; 32],
        offenders: SortedSet::empty(),
        recent: vec![RecentBlock {
            header_hash: [10; 32], state_root: [11; 32], acc_root: [12; 32], slot: 9,
            reported: { let mut m = SortedMap::empty(); m.insert([20; 32], [21; 32]); m },
        }],
        auth_pools: vec![vec![[5; 32]], vec![[5; 32]]],
        known: SortedSet::empty(),
    }
}

fn report(core: u16, pkg: u8) -> WorkReport {
    WorkReport {
        spec: AvailabilitySpec {
            package_hash: [pkg; 32], bundle_length: 0, erasure_root: [0; 32], erasure_shards: 6,
            segment_root: [pkg + 100; 32], segment_count: 0,
        },
        context: RefineContext {
            anchor_hash: [10; 32], anchor_slot: 9, anchor_state_root: [11; 32],
            anchor_acc_out_log: [12; 32], lookup_anchor_hash: [0; 32], lookup_anchor_slot: 10,
            lookup_anchor_state_root: [0; 32], prerequisites: HashSet::empty(),
        },
        core,
        authorizer_hash: [5; 32],
        auth_gas_used: 0,
        auth_trace: vec![],
        segment_root_lookup: HashDict::empty(),
        digests: vec![WorkDigest {
            service: 7, code_hash: [7; 32], payload_hash: [0; 32], gas_limit: 100,
            result: WorkResult::Ok(vec![1, 2]), gas_used: 0, import_count: 0, extrinsic_count: 0,
            extrinsic_size: 0, export_count: 0,
        }],
    }
}

/// The validators assigned to `core` under M (stub hash), in ascending order.
fn assigned(i: &ReportsInput, core: u64) -> Vec<u16> {
    let m = assignments::<StubHash>(&params(), i);
    (0..m.cores.len()).filter(|&v| m.cores[v] == core).map(|v| v as u16).collect()
}

fn cred(i: &ReportsInput, v: u16) -> Credential {
    let mut s = [0u8; 64];
    s[0] = i.active_ed[v as usize][0];
    Credential { validator: v, signature: s }
}

fn guarantee(i: &ReportsInput, core: u16, pkg: u8) -> Guarantee {
    let vs = assigned(i, core as u64);
    assert!(vs.len() >= 2, "stub assignment gives core {core} fewer than 2 validators");
    Guarantee { report: report(core, pkg), slot: 10, credential: vec![cred(i, vs[0]), cred(i, vs[1])] }
}

fn rho() -> Vec<Option<AvailAssignment>> {
    vec![None, None]
}

type R = Result<ReportsOutput, ReportsError>;

fn run_with<A: LookupAnchor + Default>(p: &Params, i: &ReportsInput, d: &SortedMap<u32, ServiceAccount>,
    rho: Vec<Option<AvailAssignment>>, xs: Vec<Guarantee>) -> R {
    guarantees::<StubHash, StubEd, A>(p, &A::default(), i, d, rho, xs)
}

fn run(i: &ReportsInput, xs: Vec<Guarantee>) -> R {
    run_with::<Yes>(&params(), i, &delta(), rho(), xs)
}

fn err(r: R) -> ReportsError {
    match r {
        Ok(_) => panic!("expected an error"),
        Err(e) => e,
    }
}

#[test]
fn baseline_ok() {
    let i = input(6);
    let g = guarantee(&i, 0, 1);
    let keys = vec![i.active_ed[g.credential[0].validator as usize], i.active_ed[g.credential[1].validator as usize]];
    let out = run(&i, vec![g]).ok().expect("baseline must pass");
    assert!(out.assignments[0].is_some() && out.assignments[1].is_none());
    assert_eq!(out.assignments[0].as_ref().unwrap().time, 10);
    assert_eq!(out.reporters.len(), 2);
    for k in keys {
        assert!(out.reporters.contains(&k));
    }
    assert_eq!(out.reported.get(&[1; 32]), Some(&[101; 32]));
}

#[test]
fn two_cores_ok() {
    let i = input(6);
    let out = run(&i, vec![guarantee(&i, 0, 1), guarantee(&i, 1, 2)]).ok().expect("two cores");
    assert!(out.assignments[0].is_some() && out.assignments[1].is_some());
}

#[test]
fn out_of_order_guarantee() {
    let i = input(6);
    assert!(err(run(&i, vec![guarantee(&i, 1, 2), guarantee(&i, 0, 1)])) == ReportsError::OutOfOrderGuarantee);
    assert!(err(run(&i, vec![guarantee(&i, 0, 1), guarantee(&i, 0, 2)])) == ReportsError::OutOfOrderGuarantee);
}

#[test]
fn bad_core_index_count() {
    let i = input(6);
    let mut g = guarantee(&i, 0, 1);
    g.report.core = 2;
    assert!(err(run(&i, vec![g])) == ReportsError::BadCoreIndex);
}

/// The second core-index check, $r_c < |\kappa'| / 3$: with 2 validators $|\kappa'| / 3 = 0$, and
/// the rotation modulo 0 keeps both on core 0.
#[test]
fn bad_core_index_validators() {
    let mut i = input(2);
    i.slot = 2; // rotation (2 mod 12) / 4 = 0
    let mut g = guarantee(&i, 0, 1);
    g.slot = 2;
    g.report.spec.erasure_shards = 2;
    assert!(err(run(&i, vec![g])) == ReportsError::BadCoreIndex);
}

#[test]
fn insufficient_guarantees() {
    let i = input(6);
    let mut g = guarantee(&i, 0, 1);
    g.credential.pop();
    assert!(err(run(&i, vec![g])) == ReportsError::InsufficientGuarantees);
}

#[test]
fn not_sorted_or_unique_guarantors() {
    let i = input(6);
    let mut g = guarantee(&i, 0, 1);
    g.credential.swap(0, 1);
    assert!(err(run(&i, vec![g])) == ReportsError::NotSortedOrUniqueGuarantors);
}

#[test]
fn future_report_slot() {
    let i = input(6);
    let mut g = guarantee(&i, 0, 1);
    g.slot = 11;
    assert!(err(run(&i, vec![g])) == ReportsError::FutureReportSlot);
}

/// $\tau' = 10$, $\mathsf{R} = 4$: the earliest slot is $4 \cdot (2 - 1) = 4$.
#[test]
fn report_epoch_before_last() {
    let i = input(6);
    let mut g = guarantee(&i, 0, 1);
    g.slot = 3;
    assert!(err(run(&i, vec![g])) == ReportsError::ReportEpochBeforeLast);
}

#[test]
fn bad_validator_index() {
    let i = input(6);
    let mut g = guarantee(&i, 0, 1);
    g.credential[1].validator = 6;
    assert!(err(run(&i, vec![g])) == ReportsError::BadValidatorIndex);
}

#[test]
fn wrong_assignment() {
    let i = input(6);
    let mut g = guarantee(&i, 0, 1);
    let other = assigned(&i, 1);
    g.credential[1] = cred(&i, *other.iter().find(|&&v| v > g.credential[0].validator).unwrap());
    assert!(err(run(&i, vec![g])) == ReportsError::WrongAssignment);
}

#[test]
fn banned_validator() {
    let mut i = input(6);
    let g = guarantee(&i, 0, 1);
    i.offenders.insert(i.active_ed[g.credential[0].validator as usize]);
    assert!(err(run(&i, vec![g])) == ReportsError::BannedValidator);
}

#[test]
fn bad_signature() {
    let i = input(6);
    let mut g = guarantee(&i, 0, 1);
    g.credential[0].signature[0] = 99;
    assert!(err(run(&i, vec![g])) == ReportsError::BadSignature);
}

#[test]
fn missing_work_results() {
    let i = input(6);
    let mut g = guarantee(&i, 0, 1);
    g.report.digests.clear();
    assert!(err(run(&i, vec![g])) == ReportsError::MissingWorkResults);
    let mut g = guarantee(&i, 0, 1);
    for _ in 0..4 {
        let mut d2 = report(0, 1).digests.remove(0);
        d2.gas_limit = 10;
        g.report.digests.push(d2);
    }
    assert!(err(run(&i, vec![g])) == ReportsError::MissingWorkResults);
}

#[test]
fn too_many_dependencies() {
    let i = input(6);
    let mut g = guarantee(&i, 0, 1);
    let mut v = Vec::new();
    for k in 0..9u8 {
        v.push([k + 30; 32]);
    }
    g.report.context.prerequisites = HashSet::from_sorted(v).unwrap();
    assert!(err(run(&i, vec![g])) == ReportsError::TooManyDependencies);
}

#[test]
fn work_report_too_big() {
    let i = input(6);
    let mut g = guarantee(&i, 0, 1);
    g.report.auth_trace = vec![0; 999];
    assert!(err(run(&i, vec![g])) == ReportsError::WorkReportTooBig);
}

#[test]
fn bad_erasure_shards() {
    let i = input(6);
    let mut g = guarantee(&i, 0, 1);
    g.report.spec.erasure_shards = 5;
    assert!(err(run(&i, vec![g])) == ReportsError::BadErasureShards);
}

#[test]
fn core_engaged() {
    let i = input(6);
    let mut r = rho();
    r[0] = Some(AvailAssignment { guarantee: guarantee(&i, 0, 9), time: 1 });
    assert!(err(run_with::<Yes>(&params(), &i, &delta(), r, vec![guarantee(&i, 0, 1)])) == ReportsError::CoreEngaged);
}

#[test]
fn core_unauthorized() {
    let i = input(6);
    let mut g = guarantee(&i, 0, 1);
    g.report.authorizer_hash = [6; 32];
    assert!(err(run(&i, vec![g])) == ReportsError::CoreUnauthorized);
}

#[test]
fn bad_service_id() {
    let i = input(6);
    let mut g = guarantee(&i, 0, 1);
    g.report.digests[0].service = 8;
    assert!(err(run(&i, vec![g])) == ReportsError::BadServiceId);
}

#[test]
fn service_item_gas_too_low() {
    let i = input(6);
    let mut g = guarantee(&i, 0, 1);
    g.report.digests[0].gas_limit = 9;
    assert!(err(run(&i, vec![g])) == ReportsError::ServiceItemGasTooLow);
}

#[test]
fn work_report_gas_too_high() {
    let i = input(6);
    let mut p = params();
    p.report_acc_gas = 99;
    assert!(err(run_with::<Yes>(&p, &i, &delta(), rho(), vec![guarantee(&i, 0, 1)])) == ReportsError::WorkReportGasTooHigh);
}

#[test]
fn refine_load_too_high() {
    let i = input(6);
    let mut g = guarantee(&i, 0, 1);
    g.report.digests[0].gas_used = 1001;
    assert!(err(run(&i, vec![g])) == ReportsError::RefineLoadTooHigh);
}

/// Each of the other four `RefineLoadTooHigh` sites, alone (STF audit m1).
#[test]
fn refine_load_too_high_imports() {
    let i = input(6);
    let mut g = guarantee(&i, 0, 1);
    g.report.digests[0].import_count = 11;
    assert!(err(run(&i, vec![g])) == ReportsError::RefineLoadTooHigh);
}

#[test]
fn refine_load_too_high_exports() {
    let i = input(6);
    let mut g = guarantee(&i, 0, 1);
    g.report.digests[0].export_count = 11;
    g.report.spec.segment_count = 11;
    assert!(err(run(&i, vec![g])) == ReportsError::RefineLoadTooHigh);
}

#[test]
fn refine_load_too_high_extrinsic_count() {
    let i = input(6);
    let mut g = guarantee(&i, 0, 1);
    g.report.digests[0].extrinsic_count = 11;
    assert!(err(run(&i, vec![g])) == ReportsError::RefineLoadTooHigh);
}

#[test]
fn refine_load_too_high_input_size() {
    let i = input(6);
    let mut g = guarantee(&i, 0, 1);
    g.report.digests[0].extrinsic_size = 100_001;
    assert!(err(run(&i, vec![g])) == ReportsError::RefineLoadTooHigh);
}

#[test]
fn bad_exports_count() {
    let i = input(6);
    let mut g = guarantee(&i, 0, 1);
    g.report.spec.segment_count = 1;
    assert!(err(run(&i, vec![g])) == ReportsError::BadExportsCount);
}

#[test]
fn bundle_too_big() {
    let i = input(6);
    let mut g = guarantee(&i, 0, 1);
    g.report.spec.bundle_length = 13904951;
    assert!(err(run(&i, vec![g])) == ReportsError::BundleTooBig);
}

#[test]
fn auth_gas_too_high() {
    let i = input(6);
    let mut g = guarantee(&i, 0, 1);
    g.report.auth_gas_used = 1001;
    assert!(err(run(&i, vec![g])) == ReportsError::AuthGasTooHigh);
}

#[test]
fn duplicate_package_in_extrinsic() {
    let i = input(6);
    assert!(err(run(&i, vec![guarantee(&i, 0, 1), guarantee(&i, 1, 1)])) == ReportsError::DuplicatePackage);
}

#[test]
fn anchor_not_recent() {
    let i = input(6);
    let mut g = guarantee(&i, 0, 1);
    g.report.context.anchor_hash = [13; 32];
    assert!(err(run(&i, vec![g])) == ReportsError::AnchorNotRecent);
}

#[test]
fn bad_state_root() {
    let i = input(6);
    let mut g = guarantee(&i, 0, 1);
    g.report.context.anchor_state_root = [13; 32];
    assert!(err(run(&i, vec![g])) == ReportsError::BadStateRoot);
}

#[test]
fn bad_beefy_mmr_root() {
    let i = input(6);
    let mut g = guarantee(&i, 0, 1);
    g.report.context.anchor_acc_out_log = [13; 32];
    assert!(err(run(&i, vec![g])) == ReportsError::BadBeefyMmrRoot);
}

#[test]
fn bad_anchor_slot() {
    let i = input(6);
    let mut g = guarantee(&i, 0, 1);
    g.report.context.anchor_slot = 8;
    assert!(err(run(&i, vec![g])) == ReportsError::BadAnchorSlot);
}

#[test]
fn lookup_anchor_too_old() {
    let i = input(6);
    let mut p = params();
    p.max_lookup_anchor_age = 4;
    let mut g = guarantee(&i, 0, 1);
    g.report.context.lookup_anchor_slot = 5;
    assert!(err(run_with::<Yes>(&p, &i, &delta(), rho(), vec![g])) == ReportsError::LookupAnchorNotRecent);
}

#[test]
fn lookup_anchor_not_an_ancestor() {
    let i = input(6);
    assert!(err(run_with::<No>(&params(), &i, &delta(), rho(), vec![guarantee(&i, 0, 1)])) == ReportsError::LookupAnchorNotRecent);
}

#[test]
fn duplicate_package_known() {
    let mut i = input(6);
    i.known.insert([1; 32]);
    assert!(err(run(&i, vec![guarantee(&i, 0, 1)])) == ReportsError::DuplicatePackage);
}

#[test]
fn segment_root_lookup_invalid() {
    let i = input(6);
    let mut g = guarantee(&i, 0, 1);
    g.report.segment_root_lookup = HashDict::from_sorted(vec![HashPair { key: [20; 32], value: [22; 32] }]).unwrap();
    assert!(err(run(&i, vec![g])) == ReportsError::SegmentRootLookupInvalid);
    // the recently reported pair, and one from the extrinsic itself, are accepted
    let mut g = guarantee(&i, 0, 1);
    g.report.segment_root_lookup = HashDict::from_sorted(vec![HashPair { key: [20; 32], value: [21; 32] }]).unwrap();
    assert!(run(&i, vec![g]).is_ok());
    let mut g = guarantee(&i, 0, 1);
    g.report.segment_root_lookup = HashDict::from_sorted(vec![HashPair { key: [2; 32], value: [102; 32] }]).unwrap();
    assert!(run(&i, vec![g, guarantee(&i, 1, 2)]).is_ok());
}

#[test]
fn dependency_missing() {
    let i = input(6);
    let mut g = guarantee(&i, 0, 1);
    g.report.context.prerequisites = HashSet::from_sorted(vec![[23; 32]]).unwrap();
    assert!(err(run(&i, vec![g])) == ReportsError::DependencyMissing);
    let mut g = guarantee(&i, 0, 1);
    g.report.context.prerequisites = HashSet::from_sorted(vec![[20; 32]]).unwrap();
    assert!(run(&i, vec![g]).is_ok());
}

#[test]
fn bad_code_hash() {
    let i = input(6);
    let mut g = guarantee(&i, 0, 1);
    g.report.digests[0].code_hash = [8; 32];
    assert!(err(run(&i, vec![g])) == ReportsError::BadCodeHash);
}
