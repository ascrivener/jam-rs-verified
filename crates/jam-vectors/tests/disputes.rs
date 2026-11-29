//! The davxy disputes STF vectors (tag v0.8.0, as pinned in jam-lean) against
//! `jam_disputes::disputes_transition`, for the tiny and the full chain.
//!
//! From the pre-state's τ, κ, λ, ψ and ρ and the input's disputes extrinsic, the Rust must give the
//! output (𝐇_O, or the error by the vectors' name) and the post-state's ψ and ρ (on an error, the
//! state is unchanged).
//!
//! Unlike jam-lean's harness (`Tests/DisputesHarness.lean`), which reads the signature verdict from
//! the expected output, this test checks the signatures themselves: Ed25519 is the proved
//! `jam_ed25519::Zip215` instance over the FIPS 180-4 SHA-512 of jam-ed25519's tests, and Blake2b
//! (for 𝓗(ℰ(r)) of each report in ρ) is the `blake2` crate's.
//!
//! jam-lean records no v0.8.1 change to §10 that alters these vectors' expected outputs
//! (`docs/gp-v0.8.1-migration.md`), so the v0.8.0 expected outputs apply unedited.

#[path = "../../jam-ed25519/tests/common/mod.rs"]
mod common;

use jam_codec::{AvailAssignment, Credential, Culprit, Disputes, Encode, Fault, Guarantee, Hash, Judgment, Verdict};
use jam_collections::SortedSet;
use jam_disputes::{disputes_transition, DisputesError, DisputesOutput, DisputesState};
use jam_ed25519::Zip215;
use jam_shuffle::Hasher;
use jam_vectors::{arr, stf_dir, work_report, Json};
use std::fs;

struct Blake2b256;
impl Hasher for Blake2b256 {
    fn hash256(m: &[u8]) -> [u8; 32] {
        use blake2::Digest;
        blake2::Blake2b::<blake2::digest::consts::U32>::digest(m).into()
    }
}

type Ed = Zip215<common::TestSha>;

fn sig(j: &Json) -> [u8; 64] {
    j.bytes().try_into().expect("64-octet signature")
}

fn hashes(j: &Json) -> Vec<Hash> {
    arr(j).iter().map(|h| h.hash()).collect()
}

fn set(j: &Json) -> SortedSet<Hash> {
    let v = hashes(j);
    let s = SortedSet::from_vec(&v);
    assert_eq!(s.as_slice(), &v[..], "ψ set in strictly ascending order");
    s
}

fn psi(j: &Json) -> DisputesState {
    DisputesState { good: set(j.get("good")), bad: set(j.get("bad")), wonky: set(j.get("wonky")), offenders: set(j.get("offenders")) }
}

fn ed_keys(j: &Json) -> Vec<Hash> {
    arr(j).iter().map(|v| v.get("ed25519").hash()).collect()
}

fn rho(j: &Json) -> Vec<Option<AvailAssignment>> {
    arr(j)
        .iter()
        .map(|e| match e {
            Json::Null => None,
            _ => {
                let g = e.get("guarantee");
                Some(AvailAssignment {
                    guarantee: Guarantee {
                        report: work_report(g.get("report")),
                        slot: g.get("slot").u64() as u32,
                        credential: arr(g.get("signatures"))
                            .iter()
                            .map(|c| Credential { validator: c.get("validator_index").u64() as u16, signature: sig(c.get("signature")) })
                            .collect(),
                    },
                    time: e.get("registered_slot").u64() as u32,
                })
            }
        })
        .collect()
}

/// ρ as comparable values: each core's report encoding and timeslot, or `None`.
fn rho_key(r: &[Option<AvailAssignment>]) -> Vec<Option<(Vec<u8>, u32)>> {
    r.iter()
        .map(|o| {
            o.as_ref().map(|a| {
                let mut e = Vec::new();
                a.guarantee.report.encode(&mut e);
                (e, a.time)
            })
        })
        .collect()
}

fn disputes(j: &Json) -> Disputes {
    Disputes {
        verdicts: arr(j.get("verdicts"))
            .iter()
            .map(|v| Verdict {
                target: v.get("target").hash(),
                age: v.get("age").u64() as u32,
                votes: arr(v.get("votes"))
                    .iter()
                    .map(|x| Judgment {
                        valid: matches!(x.get("vote"), Json::Bool(true)),
                        index: x.get("index").u64() as u16,
                        signature: sig(x.get("signature")),
                    })
                    .collect(),
            })
            .collect(),
        culprits: arr(j.get("culprits"))
            .iter()
            .map(|c| Culprit { target: c.get("target").hash(), key: c.get("key").hash(), signature: sig(c.get("signature")) })
            .collect(),
        faults: arr(j.get("faults"))
            .iter()
            .map(|f| Fault {
                target: f.get("target").hash(),
                valid: matches!(f.get("vote"), Json::Bool(true)),
                key: f.get("key").hash(),
                signature: sig(f.get("signature")),
            })
            .collect(),
    }
}

fn err_name(e: &DisputesError) -> &'static str {
    match e {
        DisputesError::AlreadyJudged => "already_judged",
        DisputesError::BadVoteSplit => "bad_vote_split",
        DisputesError::VerdictsNotSortedUnique => "verdicts_not_sorted_unique",
        DisputesError::JudgementsNotSortedUnique => "judgements_not_sorted_unique",
        DisputesError::CulpritsNotSortedUnique => "culprits_not_sorted_unique",
        DisputesError::FaultsNotSortedUnique => "faults_not_sorted_unique",
        DisputesError::NotEnoughFaults => "not_enough_faults",
        DisputesError::CulpritsVerdictNotBad => "culprits_verdict_not_bad",
        DisputesError::FaultVerdictWrong => "fault_verdict_wrong",
        DisputesError::OffenderAlreadyReported => "offender_already_reported",
        DisputesError::BadJudgementAge => "bad_judgement_age",
        DisputesError::BadValidatorIndex => "bad_validator_index",
        DisputesError::BadSignature => "bad_signature",
        DisputesError::BadGuarantorKey => "bad_guarantor_key",
        DisputesError::BadAuditorKey => "bad_auditor_key",
        DisputesError::BadVotesCount => "bad_votes_count",
        DisputesError::TooManyVerdicts => "too_many_verdicts",
        DisputesError::TooManyCulprits => "too_many_culprits",
        DisputesError::TooManyFaults => "too_many_faults",
    }
}

fn sets(s: &DisputesState) -> [Vec<Hash>; 4] {
    [s.good.as_slice().to_vec(), s.bad.as_slice().to_vec(), s.wonky.as_slice().to_vec(), s.offenders.as_slice().to_vec()]
}

/// 𝖤 of each chain.
fn epoch_len(chain: &str) -> u32 {
    match chain {
        "tiny" => 12,
        _ => 600,
    }
}

#[test]
fn disputes_vectors() {
    let mut n = 0;
    for chain in ["tiny", "full"] {
        let mut names: Vec<_> = fs::read_dir(stf_dir("disputes", chain))
            .unwrap()
            .map(|e| e.unwrap().path())
            .filter(|p| p.extension().is_some_and(|x| x == "json"))
            .collect();
        names.sort();
        assert!(!names.is_empty(), "{chain}: no vectors");
        for path in names {
            let name = path.display().to_string();
            let j = Json::parse(&fs::read_to_string(&path).unwrap()).unwrap();
            let pre = j.get("pre_state");
            let post = j.get("post_state");
            let psi0 = psi(pre.get("psi"));
            let rho0 = rho(pre.get("rho"));
            let rho0_key = rho_key(&rho0);
            let got = disputes_transition::<Blake2b256, Ed>(
                epoch_len(chain),
                pre.get("tau").u64() as u32,
                &ed_keys(pre.get("kappa")),
                &ed_keys(pre.get("lambda")),
                &psi0,
                rho0,
                &disputes(j.get("input").get("disputes")),
            );
            let (out_k, out) = j.get("output").variant();
            let (state, rho1): ([Vec<Hash>; 4], Vec<Option<(Vec<u8>, u32)>>) = match got {
                Ok(DisputesOutput { state, assignments, offenders_mark }) => {
                    assert_eq!(out_k, "ok", "{name}: Rust ok, expected {out_k}");
                    assert_eq!(offenders_mark, hashes(out.get("offenders_mark")), "{name}: H_O");
                    (sets(&state), rho_key(&assignments))
                }
                Err(e) => {
                    assert_eq!(out_k, "err", "{name}: Rust err {}, expected ok", err_name(&e));
                    assert_eq!(err_name(&e), out.str(), "{name}: error");
                    (sets(&psi0), rho0_key)
                }
            };
            assert_eq!(state, sets(&psi(post.get("psi"))), "{name}: ψ′");
            assert_eq!(rho1, rho_key(&rho(post.get("rho"))), "{name}: ρ‡");
            n += 1;
        }
    }
    assert!(n >= 50);
}
