//! The assurances transition with stub crypto (the logic only; crypto is a parameter): one test per
//! error that only that check catches, and the outputs R and ρ'.

use jam_assurances::*;
use jam_codec::{Assurance, AvailAssignment, AvailabilitySpec, Guarantee, HashDict, HashSet, RefineContext, WorkReport};

/// A stand-in hash: the first 32 octets of the input, zero-padded (any function will do here).
struct StubHash;
impl jam_hash::Blake2b256 for StubHash {
    fn hash256(m: &[u8]) -> [u8; 32] {
        let mut h = [0u8; 32];
        let mut i = 0;
        while i < 32 && i < m.len() {
            h[i] = m[i];
            i += 1;
        }
        h
    }
}

/// A stand-in signature check: valid iff the signature's first octet equals the key's first octet.
struct StubEd;
impl jam_ed25519::EdVerify for StubEd {
    fn ed_verify(key: &[u8], _msg: &[u8], sig: &[u8]) -> bool {
        sig[0] == key[0]
    }
}

fn report(core: u16, tag: u8) -> WorkReport {
    WorkReport {
        spec: AvailabilitySpec {
            package_hash: [tag; 32],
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
        core,
        authorizer_hash: [0; 32],
        auth_gas_used: 0,
        auth_trace: vec![],
        segment_root_lookup: HashDict::empty(),
        digests: vec![],
    }
}

fn assignment(core: u16, tag: u8, time: u32) -> Option<AvailAssignment> {
    Some(AvailAssignment {
        guarantee: Guarantee { report: report(core, tag), slot: time, credential: vec![] },
        time,
    })
}

/// 6 validators with keys whose first octet is their index; 2 cores, both engaged at slot 10.
fn input() -> AssurancesInput {
    let mut keys = Vec::new();
    for v in 0..6u8 {
        keys.push([v; 32]);
    }
    AssurancesInput { slot: 12, parent: [9; 32], active_ed: keys, post_active_count: 6 }
}

fn rho() -> Vec<Option<AvailAssignment>> {
    vec![assignment(0, 1, 10), assignment(1, 2, 10)]
}

fn assurance(v: u16, bits: Vec<bool>) -> Assurance {
    let mut s = [0u8; 64];
    s[0] = v as u8;
    Assurance { bitfield: bits, assurer: v, signature: s }
}

fn run(i: &AssurancesInput, rho: Vec<Option<AvailAssignment>>, xs: &[Assurance])
    -> Result<(Vec<WorkReport>, Vec<Option<AvailAssignment>>), AssurancesError> {
    assurances::<StubHash, StubEd>(5, i, rho, xs)
}

fn err_name(r: Result<(Vec<WorkReport>, Vec<Option<AvailAssignment>>), AssurancesError>) -> &'static str {
    match r {
        Ok(_) => "ok",
        Err(AssurancesError::BadValidatorIndex) => "badValidatorIndex",
        Err(AssurancesError::CoreNotEngaged) => "coreNotEngaged",
        Err(AssurancesError::BadSignature) => "badSignature",
        Err(AssurancesError::NotSortedOrUniqueAssurers) => "notSortedOrUniqueAssurers",
    }
}

#[test]
fn bad_validator_index_alone() {
    let xs = [assurance(0, vec![true, false]), assurance(6, vec![true, false])];
    assert_eq!(err_name(run(&input(), rho(), &xs)), "badValidatorIndex");
}

#[test]
fn not_sorted_alone() {
    let xs = [assurance(2, vec![true, false]), assurance(2, vec![true, false])];
    assert_eq!(err_name(run(&input(), rho(), &xs)), "notSortedOrUniqueAssurers");
    let xs = [assurance(3, vec![true, false]), assurance(2, vec![true, false])];
    assert_eq!(err_name(run(&input(), rho(), &xs)), "notSortedOrUniqueAssurers");
}

#[test]
fn bad_signature_alone() {
    let mut a = assurance(1, vec![true, false]);
    a.signature[0] = 7;
    assert_eq!(err_name(run(&input(), rho(), &[a])), "badSignature");
}

#[test]
fn core_not_engaged_alone() {
    let r = vec![assignment(0, 1, 10), None];
    let xs = [assurance(0, vec![false, true])];
    assert_eq!(err_name(run(&input(), r, &xs)), "coreNotEngaged");
}

/// Errors come in jam-lean's order within an assurance: index, order, signature, bits.
#[test]
fn check_order() {
    // order before signature
    let mut a = assurance(1, vec![true, false]);
    a.signature[0] = 7;
    let xs = [assurance(2, vec![true, false]), a];
    assert_eq!(err_name(run(&input(), rho(), &xs)), "notSortedOrUniqueAssurers");
    // signature before bits
    let r = vec![assignment(0, 1, 10), None];
    let mut a = assurance(0, vec![false, true]);
    a.signature[0] = 7;
    assert_eq!(err_name(run(&input(), r, &[a])), "badSignature");
}

/// 5 of 6 assure core 0 (> 2/3), 4 of 6 assure core 1 (not > 2/3).
#[test]
fn availability_and_rho() {
    let mut xs = Vec::new();
    for v in 0..5u16 {
        xs.push(assurance(v, vec![true, v < 4]));
    }
    let (r, out) = run(&input(), rho(), &xs).ok().unwrap();
    assert_eq!(r.len(), 1);
    assert_eq!(r[0].core, 0);
    assert!(out[0].is_none());
    assert!(out[1].is_some());
}

/// Timeout: H_T ≥ t + U clears the core; H_T = t + U − 1 keeps it.
#[test]
fn timeout() {
    let mut i = input();
    i.slot = 15;
    let (_, out) = run(&i, rho(), &[]).ok().unwrap();
    assert!(out[0].is_none() && out[1].is_none());
    i.slot = 14;
    let (_, out) = run(&i, rho(), &[]).ok().unwrap();
    assert!(out[0].is_some() && out[1].is_some());
}

/// |κ| ≠ |κ'| clears every core.
#[test]
fn validator_set_change() {
    let mut i = input();
    i.post_active_count = 7;
    let (r, out) = run(&i, rho(), &[]).ok().unwrap();
    assert!(r.is_empty());
    assert!(out[0].is_none() && out[1].is_none());
}

/// A core whose report has the same encoding as an available core's is cleared too.
#[test]
fn same_encoding_cleared() {
    let r = vec![assignment(0, 1, 10), assignment(0, 1, 10)];
    let mut xs = Vec::new();
    for v in 0..5u16 {
        xs.push(assurance(v, vec![true, false]));
    }
    let (rs, out) = run(&input(), r, &xs).ok().unwrap();
    assert_eq!(rs.len(), 1);
    assert!(out[0].is_none() && out[1].is_none());
}

/// E(bits): least significant bit first, ⌈n/8⌉ octets (the message the signature covers).
#[test]
fn message_layout() {
    let mut bits = vec![false; 10];
    bits[0] = true;
    bits[9] = true;
    let m = assurance_message::<StubHash>(&[9; 32], &bits);
    assert_eq!(&m[..13], b"jam_available");
    // StubHash returns its input's first 32 octets: the parent hash.
    assert_eq!(&m[13..], &[9u8; 32]);
    let m2 = assurance_message::<StubHash>(&[9; 32], &[]);
    assert_eq!(m.len(), m2.len());
}

// ---- mutation triage (docs/audits/2026-12-mutation-triage.md) ----

/// 7 validators: ⌊2·7/3⌋ = 4, so 5 assurances make core 0 available (a count of validators not
/// divisible by 3, where the rounding term matters).
#[test]
fn availability_with_seven_validators() {
    let mut i = input();
    i.active_ed.push([6; 32]);
    i.post_active_count = 7;
    let mut xs = Vec::new();
    for v in 0..5u16 {
        xs.push(assurance(v, vec![true, false]));
    }
    let (r, out) = run(&i, rho(), &xs).ok().unwrap();
    assert_eq!(r.len(), 1);
    assert!(out[0].is_none() && out[1].is_some());
    // 4 of 7 is not enough
    let (r, _) = run(&i, rho(), &xs[..4]).ok().unwrap();
    assert!(r.is_empty());
}

/// A bitfield shorter than the cores reads as unset past its end.
#[test]
fn short_bitfield_reads_unset() {
    let mut xs = Vec::new();
    for v in 0..5u16 {
        xs.push(assurance(v, vec![true]));
    }
    let (r, out) = run(&input(), rho(), &xs).ok().unwrap();
    assert_eq!(r.len(), 1);
    assert!(out[0].is_none() && out[1].is_some());
}
