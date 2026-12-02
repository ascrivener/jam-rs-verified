use super::*;
use jam_codec::{AvailabilitySpec, Guarantee, HashDict, HashSet, RefineContext, WorkReport};

/// A toy hash (not Blake2b): position-weighted wrapping sums.
fn toy(m: &[u8]) -> [u8; 32] {
    let mut h = [0u8; 32];
    for (i, &b) in m.iter().enumerate() {
        let k = i % 32;
        h[k] = h[k].wrapping_mul(31).wrapping_add(b).wrapping_add(i as u8);
    }
    h[0] ^= m.len() as u8;
    h
}

struct Toy;
impl jam_hash::Blake2b256 for Toy {
    fn hash256(m: &[u8]) -> [u8; 32] {
        toy(m)
    }
}

/// A toy signature scheme: a signature is valid when its first 32 octets are the toy hash of the
/// key and message.
struct ToySig;
impl EdVerify for ToySig {
    fn ed_verify(key: &[u8], msg: &[u8], sig: &[u8]) -> bool {
        let mut m = key.to_vec();
        m.extend_from_slice(msg);
        sig[..32] == toy(&m)
    }
}

fn sign(key: &Hash, msg: &[u8]) -> [u8; 64] {
    let mut m = key.to_vec();
    m.extend_from_slice(msg);
    let mut s = [0u8; 64];
    s[..32].copy_from_slice(&toy(&m));
    s
}

fn h(x: u8) -> Hash {
    [x; 32]
}

/// Six validators (keys 1..=6 active, 11..=16 previous): 5 votes per verdict.
fn active() -> Vec<Hash> {
    (1..=6).map(h).collect()
}
fn previous() -> Vec<Hash> {
    (11..=16).map(h).collect()
}

const E: u32 = 12;
const SLOT: u32 = 24; // epoch 2

fn empty_state() -> DisputesState {
    DisputesState {
        good: SortedSet::empty(),
        bad: SortedSet::empty(),
        wonky: SortedSet::empty(),
        offenders: SortedSet::empty(),
    }
}

/// A verdict on `r` at epoch `age` with judges `0..5` voting `valid[i]`, signed by the right keys.
fn verdict(r: Hash, age: u32, valid: [bool; 5]) -> Verdict {
    let keys = if age == 2 { active() } else { previous() };
    let votes = (0..5)
        .map(|i| Judgment { valid: valid[i], index: i as u16, signature: sign(&keys[i], &vote_message(valid[i], &r)) })
        .collect();
    Verdict { target: r, age, votes }
}

fn culprit(r: Hash, key: Hash) -> Culprit {
    Culprit { target: r, key, signature: sign(&key, &guarantee_message(&r)) }
}

fn fault(r: Hash, valid: bool, key: Hash) -> Fault {
    Fault { target: r, valid, key, signature: sign(&key, &vote_message(valid, &r)) }
}

fn run(psi: &DisputesState, x: &Disputes) -> Result<DisputesOutput, DisputesError> {
    disputes_transition::<Toy, ToySig>(E, SLOT, &active(), &previous(), psi, vec![], x)
}

fn err(r: Result<DisputesOutput, DisputesError>) -> &'static str {
    match r {
        Ok(_) => "ok",
        Err(e) => match e {
            DisputesError::AlreadyJudged => "AlreadyJudged",
            DisputesError::BadVoteSplit => "BadVoteSplit",
            DisputesError::VerdictsNotSortedUnique => "VerdictsNotSortedUnique",
            DisputesError::JudgementsNotSortedUnique => "JudgementsNotSortedUnique",
            DisputesError::CulpritsNotSortedUnique => "CulpritsNotSortedUnique",
            DisputesError::FaultsNotSortedUnique => "FaultsNotSortedUnique",
            DisputesError::NotEnoughFaults => "NotEnoughFaults",
            DisputesError::CulpritsVerdictNotBad => "CulpritsVerdictNotBad",
            DisputesError::FaultVerdictWrong => "FaultVerdictWrong",
            DisputesError::OffenderAlreadyReported => "OffenderAlreadyReported",
            DisputesError::BadJudgementAge => "BadJudgementAge",
            DisputesError::BadValidatorIndex => "BadValidatorIndex",
            DisputesError::BadSignature => "BadSignature",
            DisputesError::BadGuarantorKey => "BadGuarantorKey",
            DisputesError::BadAuditorKey => "BadAuditorKey",
            DisputesError::BadVotesCount => "BadVotesCount",
            DisputesError::TooManyVerdicts => "TooManyVerdicts",
            DisputesError::TooManyCulprits => "TooManyCulprits",
            DisputesError::TooManyFaults => "TooManyFaults",
        },
    }
}

const BAD: [bool; 5] = [false; 5];
const GOOD: [bool; 5] = [true; 5];
const WONKY: [bool; 5] = [true, true, false, false, false];

fn d(verdicts: Vec<Verdict>, culprits: Vec<Culprit>, faults: Vec<Fault>) -> Disputes {
    Disputes { verdicts, culprits, faults }
}

/// A valid bad verdict with two culprits (the base of several negative tests).
fn bad_case() -> Disputes {
    d(vec![verdict(h(50), 2, BAD)], vec![culprit(h(50), h(1)), culprit(h(50), h(2))], vec![])
}

#[test]
fn valid_cases() {
    // bad verdict, with culprits
    let o = run(&empty_state(), &bad_case()).ok().unwrap();
    assert_eq!(o.state.bad.as_slice(), &[h(50)]);
    assert_eq!(o.state.offenders.as_slice(), &[h(1), h(2)]);
    assert_eq!(o.offenders_mark, vec![h(1), h(2)]);
    // good verdict with a fault (a judge who voted invalid on a good report... valid=false)
    let x = d(vec![verdict(h(60), 2, GOOD)], vec![], vec![fault(h(60), false, h(3))]);
    let o = run(&empty_state(), &x).ok().unwrap();
    assert_eq!(o.state.good.as_slice(), &[h(60)]);
    assert_eq!(o.offenders_mark, vec![h(3)]);
    // wonky verdict from the previous epoch's validators
    let o = run(&empty_state(), &d(vec![verdict(h(70), 1, WONKY)], vec![], vec![])).ok().unwrap();
    assert_eq!(o.state.wonky.as_slice(), &[h(70)]);
    // the empty extrinsic
    assert_eq!(err(run(&empty_state(), &d(vec![], vec![], vec![]))), "ok");
}

/// Each rejection path, caught by its own check alone.
#[test]
fn each_error_alone() {
    let s = empty_state();
    // length bounds
    let many: Vec<Verdict> = (0..17u8).map(|i| verdict(h(100 + i), 2, BAD)).collect();
    assert_eq!(err(run(&s, &d(many, vec![], vec![]))), "TooManyVerdicts");
    let mut keys: Vec<Hash> = (0..17u8).map(|i| h(200 + i)).collect();
    keys.sort();
    let cs: Vec<Culprit> = keys.iter().map(|k| culprit(h(50), *k)).collect();
    assert_eq!(err(run(&s, &d(vec![], cs, vec![]))), "TooManyCulprits");
    let fs: Vec<Fault> = keys.iter().map(|k| fault(h(50), true, *k)).collect();
    assert_eq!(err(run(&s, &d(vec![], vec![], fs))), "TooManyFaults");
    // verdict order (equal targets)
    let x = d(vec![verdict(h(50), 2, BAD), verdict(h(50), 2, BAD)], vec![], vec![]);
    assert_eq!(err(run(&s, &x)), "VerdictsNotSortedUnique");
    // age: epoch 0 is neither 2 nor 1
    assert_eq!(err(run(&s, &d(vec![verdict(h(50), 0, BAD)], vec![], vec![]))), "BadJudgementAge");
    // judgment order
    let mut v = verdict(h(50), 2, BAD);
    v.votes.swap(0, 1);
    assert_eq!(err(run(&s, &d(vec![v], vec![], vec![]))), "JudgementsNotSortedUnique");
    // vote count
    let mut v = verdict(h(50), 2, BAD);
    v.votes.pop();
    assert_eq!(err(run(&s, &d(vec![v], vec![], vec![]))), "BadVotesCount");
    // judge index
    let mut v = verdict(h(50), 2, BAD);
    v.votes[4].index = 6;
    assert_eq!(err(run(&s, &d(vec![v], vec![], vec![]))), "BadValidatorIndex");
    // verdict signature
    let mut v = verdict(h(50), 2, BAD);
    v.votes[2].signature[0] ^= 1;
    assert_eq!(err(run(&s, &d(vec![v], vec![], vec![]))), "BadSignature");
    // already judged
    let mut judged = empty_state();
    judged.wonky.insert(h(50));
    assert_eq!(err(run(&judged, &bad_case())), "AlreadyJudged");
    // vote split: 1 positive of 5 is none of 5, 0, 2
    let v = verdict(h(50), 2, [true, false, false, false, false]);
    assert_eq!(err(run(&s, &d(vec![v], vec![], vec![]))), "BadVoteSplit");
    // culprit order
    let mut x = bad_case();
    x.culprits.swap(0, 1);
    assert_eq!(err(run(&s, &x)), "CulpritsNotSortedUnique");
    // culprit's verdict not bad
    let x = d(vec![verdict(h(50), 2, BAD)], vec![culprit(h(51), h(1))], vec![]);
    assert_eq!(err(run(&s, &x)), "CulpritsVerdictNotBad");
    // culprit key unknown
    let x = d(vec![verdict(h(50), 2, BAD)], vec![culprit(h(50), h(99))], vec![]);
    assert_eq!(err(run(&s, &x)), "BadGuarantorKey");
    // culprit key already an offender
    let mut off = empty_state();
    off.offenders.insert(h(1));
    let x = d(vec![verdict(h(50), 2, BAD)], vec![culprit(h(50), h(1))], vec![]);
    assert_eq!(err(run(&off, &x)), "OffenderAlreadyReported");
    // culprit signature
    let mut x = bad_case();
    x.culprits[1].signature[5] ^= 1;
    assert_eq!(err(run(&s, &x)), "BadSignature");
    // fault order
    let x = d(vec![verdict(h(60), 2, GOOD)], vec![], vec![fault(h(60), false, h(4)), fault(h(60), false, h(3))]);
    assert_eq!(err(run(&s, &x)), "FaultsNotSortedUnique");
    // fault's verdict wrong: a fault claiming valid on a good report
    let x = d(vec![verdict(h(60), 2, GOOD)], vec![], vec![fault(h(60), true, h(3))]);
    assert_eq!(err(run(&s, &x)), "FaultVerdictWrong");
    // fault key unknown
    let x = d(vec![verdict(h(60), 2, GOOD)], vec![], vec![fault(h(60), false, h(99))]);
    assert_eq!(err(run(&s, &x)), "BadAuditorKey");
    // fault key already an offender
    let mut off3 = empty_state();
    off3.offenders.insert(h(3));
    let x = d(vec![verdict(h(60), 2, GOOD)], vec![], vec![fault(h(60), false, h(3))]);
    assert_eq!(err(run(&off3, &x)), "OffenderAlreadyReported");
    // fault signature
    let mut f = fault(h(60), false, h(3));
    f.signature[7] ^= 1;
    assert_eq!(err(run(&s, &d(vec![verdict(h(60), 2, GOOD)], vec![], vec![f]))), "BadSignature");
    // a good verdict without a fault
    assert_eq!(err(run(&s, &d(vec![verdict(h(60), 2, GOOD)], vec![], vec![]))), "NotEnoughFaults");
}

fn report(core: u16) -> WorkReport {
    WorkReport {
        spec: AvailabilitySpec {
            package_hash: h(core as u8),
            bundle_length: 0,
            erasure_root: h(0),
            erasure_shards: 0,
            segment_root: h(0),
            segment_count: 0,
        },
        context: RefineContext {
            anchor_hash: h(0),
            anchor_slot: 0,
            anchor_state_root: h(0),
            anchor_acc_out_log: h(0),
            lookup_anchor_hash: h(0),
            lookup_anchor_slot: 0,
            lookup_anchor_state_root: h(0),
            prerequisites: HashSet::empty(),
        },
        core,
        authorizer_hash: h(0),
        auth_gas_used: 0,
        auth_trace: vec![],
        segment_root_lookup: HashDict::empty(),
        digests: vec![],
    }
}

fn assign(core: u16) -> Option<AvailAssignment> {
    Some(AvailAssignment { guarantee: Guarantee { report: report(core), slot: 0, credential: vec![] }, time: 0 })
}

#[test]
fn clears_bad_and_wonky_reports() {
    let enc = |c: u16| {
        let mut e = Vec::new();
        report(c).encode(&mut e);
        toy(&e)
    };
    let (r0, r1) = (enc(0), enc(1));
    let (lo, hi) = if r0 < r1 { (r0, r1) } else { (r1, r0) };
    // a bad verdict on one report, a wonky one on the other: both cleared
    let x = d(vec![verdict(lo, 2, BAD), verdict(hi, 2, WONKY)], vec![culprit(lo, h(1)), culprit(lo, h(2))], vec![]);
    let o = disputes_transition::<Toy, ToySig>(E, SLOT, &active(), &previous(), &empty_state(),
        vec![assign(0), None, assign(1)], &x).ok().unwrap();
    assert!(o.assignments.iter().all(|a| a.is_none()));
    assert_eq!(o.assignments.len(), 3);
    // only the wonky one: the other stays
    let x = d(vec![verdict(r1, 2, WONKY)], vec![], vec![]);
    let o = disputes_transition::<Toy, ToySig>(E, SLOT, &active(), &previous(), &empty_state(),
        vec![assign(0), assign(1)], &x).ok().unwrap();
    assert!(o.assignments[0].is_some() && o.assignments[1].is_none());
}

// Mutation triage (docs/audits/2026-12-mutation-triage.md): the good threshold ⌊2k/3⌋ + 1 for k not
// divisible by 3 (the vectors use k = 6 and 1023, where the k mod 3 term vanishes).
#[test]
fn verdict_outcome_threshold_for_any_k() {
    let votes = |good: usize, k: usize| -> Vec<Judgment> {
        (0..k).map(|i| Judgment { valid: i < good, index: i as u16, signature: [0; 64] }).collect()
    };
    for k in 1..=12usize {
        let need = 2 * k / 3 + 1;
        for good in 0..=k {
            let got = verdict_outcome(k, &votes(good, k));
            if good == need {
                assert_eq!(got, Some(Outcome::Good), "k = {k}, good = {good}");
            } else if good == 0 {
                assert_eq!(got, Some(Outcome::Bad), "k = {k}");
            } else if good == k / 3 {
                assert_eq!(got, Some(Outcome::Wonky), "k = {k}");
            } else {
                assert_eq!(got, None, "k = {k}, good = {good}");
            }
        }
    }
}
