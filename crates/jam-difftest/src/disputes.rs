//! Differential cases for `jam_disputes` (GP §10). Each line is checked by the `disp` arm of
//! `lean/DiffTest/JamDisputes.lean`.
//!
//! Ed25519 is a toy verifier defined identically on both sides: a signature is valid when its first
//! 32 octets are the toy hash of key ⌢ message (`toy` below and `DiffTest.JamDisputes.toyNat`).
//! $\rho$ is all-empty, so the Blake2b parameter is never called (the clearing of $\rho$ is covered by
//! the crate's unit test `clears_bad_and_wonky_reports` and by the proof). Cryptography is a
//! parameter of the theorems; these cases check the generated Lean against the compiled Rust.
//!
//! The extrinsics are built valid and then, in most cases, broken by one random mutation, so every
//! check of the transition is reached.

use std::io::{self, Write};

use jam_codec::{AvailAssignment, Culprit, Disputes, Fault, Hash, Judgment, Verdict};
use jam_collections::SortedSet;
use jam_disputes::{
    disputes_transition, epoch_of, guarantee_message, vote_message, DisputesError, DisputesState,
};
use jam_ed25519::EdVerify;

use crate::{hex, Lcg};

/// The toy hash: position-weighted wrapping sums, then the length into octet 0.
fn toy(m: &[u8]) -> [u8; 32] {
    let mut h = [0u8; 32];
    for (i, &b) in m.iter().enumerate() {
        let k = i % 32;
        h[k] = h[k].wrapping_mul(31).wrapping_add(b).wrapping_add(i as u8);
    }
    h[0] ^= m.len() as u8;
    h
}

struct ToySig;
impl EdVerify for ToySig {
    fn ed_verify(key: &[u8], msg: &[u8], sig: &[u8]) -> bool {
        let mut m = key.to_vec();
        m.extend_from_slice(msg);
        sig.len() >= 32 && sig[..32] == toy(&m)
    }
}

/// Never called: $\rho$ is all-empty.
struct NoHash;
impl jam_hash::Blake2b256 for NoHash {
    fn hash256(_m: &[u8]) -> [u8; 32] {
        [0u8; 32]
    }
}

fn sign(key: &Hash, msg: &[u8]) -> [u8; 64] {
    let mut m = key.to_vec();
    m.extend_from_slice(msg);
    let mut s = [0u8; 64];
    s[..32].copy_from_slice(&toy(&m));
    s
}

fn pick(rng: &mut Lcg, n: usize) -> usize {
    (rng.next() % n as u64) as usize
}

/// A sorted distinct subset of `xs` of size at most `k` (`k` below `kmax`, drawn here).
fn subset(rng: &mut Lcg, xs: &[Hash], kmax: usize) -> Vec<Hash> {
    let k = pick(rng, kmax);
    let mut v: Vec<Hash> = Vec::new();
    for _ in 0..k {
        let h = xs[pick(rng, xs.len())];
        if !v.contains(&h) {
            v.push(h);
        }
    }
    v.sort();
    v
}

fn set_of(xs: &[Hash]) -> SortedSet<Hash> {
    let mut s = SortedSet::empty();
    for h in xs {
        s.insert(*h);
    }
    s
}

fn hashes_s(xs: &[Hash]) -> String {
    if xs.is_empty() {
        "-".to_string()
    } else {
        xs.iter().map(|h| hex(h)).collect::<Vec<_>>().join(",")
    }
}

fn b(v: bool) -> u8 {
    v as u8
}

pub(crate) fn verdicts_s(vs: &[Verdict]) -> String {
    if vs.is_empty() {
        return "-".to_string();
    }
    vs.iter()
        .map(|v| {
            let votes = if v.votes.is_empty() {
                "-".to_string()
            } else {
                v.votes.iter().map(|j| format!("{}.{}.{}", b(j.valid), j.index, hex(&j.signature))).collect::<Vec<_>>().join("+")
            };
            format!("{}/{}/{}", hex(&v.target), v.age, votes)
        })
        .collect::<Vec<_>>()
        .join(",")
}

pub(crate) fn culprits_s(cs: &[Culprit]) -> String {
    if cs.is_empty() {
        return "-".to_string();
    }
    cs.iter().map(|c| format!("{}/{}/{}", hex(&c.target), hex(&c.key), hex(&c.signature))).collect::<Vec<_>>().join(",")
}

pub(crate) fn faults_s(fs: &[Fault]) -> String {
    if fs.is_empty() {
        return "-".to_string();
    }
    fs.iter()
        .map(|f| format!("{}/{}/{}/{}", hex(&f.target), b(f.valid), hex(&f.key), hex(&f.signature)))
        .collect::<Vec<_>>()
        .join(",")
}

fn err_index(e: &DisputesError) -> u8 {
    match e {
        DisputesError::AlreadyJudged => 0,
        DisputesError::BadVoteSplit => 1,
        DisputesError::VerdictsNotSortedUnique => 2,
        DisputesError::JudgementsNotSortedUnique => 3,
        DisputesError::CulpritsNotSortedUnique => 4,
        DisputesError::FaultsNotSortedUnique => 5,
        DisputesError::NotEnoughFaults => 6,
        DisputesError::CulpritsVerdictNotBad => 7,
        DisputesError::FaultVerdictWrong => 8,
        DisputesError::OffenderAlreadyReported => 9,
        DisputesError::BadJudgementAge => 10,
        DisputesError::BadValidatorIndex => 11,
        DisputesError::BadSignature => 12,
        DisputesError::BadGuarantorKey => 13,
        DisputesError::BadAuditorKey => 14,
        DisputesError::BadVotesCount => 15,
        DisputesError::TooManyVerdicts => 16,
        DisputesError::TooManyCulprits => 17,
        DisputesError::TooManyFaults => 18,
    }
}

/// One random mutation of a valid extrinsic or state.
fn mutate(rng: &mut Lcg, x: &mut Disputes, sets: &mut [Vec<Hash>; 4], targets: &[Hash], keys: &[Hash]) {
    match rng.next() % 14 {
        0 if !x.verdicts.is_empty() => {
            let i = pick(rng, x.verdicts.len());
            if !x.verdicts[i].votes.is_empty() {
                let j = pick(rng, x.verdicts[i].votes.len());
                x.verdicts[i].votes[j].signature[pick(rng, 32)] ^= 1;
            }
        }
        1 if !x.verdicts.is_empty() => {
            let i = pick(rng, x.verdicts.len());
            x.verdicts[i].age = x.verdicts[i].age.wrapping_add(1 + (rng.next() % 3) as u32);
        }
        2 if !x.verdicts.is_empty() => {
            let i = pick(rng, x.verdicts.len());
            if !x.verdicts[i].votes.is_empty() {
                let j = pick(rng, x.verdicts[i].votes.len());
                x.verdicts[i].votes[j].index = (rng.next() % 9) as u16;
            }
        }
        3 if !x.verdicts.is_empty() => {
            let i = pick(rng, x.verdicts.len());
            if !x.verdicts[i].votes.is_empty() {
                let j = pick(rng, x.verdicts[i].votes.len());
                x.verdicts[i].votes[j].valid = !x.verdicts[i].votes[j].valid;
            }
        }
        4 if !x.verdicts.is_empty() => {
            let i = pick(rng, x.verdicts.len());
            if rng.next() % 2 == 0 {
                x.verdicts[i].votes.pop();
            } else if let Some(j) = x.verdicts[i].votes.last() {
                let j = Judgment { valid: j.valid, index: j.index, signature: j.signature };
                x.verdicts[i].votes.push(j);
            }
        }
        5 if x.verdicts.len() >= 2 => x.verdicts.swap(0, 1),
        6 if !x.verdicts.is_empty() => {
            let t = x.verdicts[pick(rng, x.verdicts.len())].target;
            sets[pick(rng, 3)].push(t);
        }
        7 if !x.culprits.is_empty() => {
            let i = pick(rng, x.culprits.len());
            match rng.next() % 3 {
                0 => x.culprits[i].signature[pick(rng, 32)] ^= 1,
                1 => x.culprits[i].key = keys[pick(rng, keys.len())],
                _ => x.culprits[i].target = targets[pick(rng, targets.len())],
            }
        }
        8 if x.culprits.len() >= 2 => x.culprits.swap(0, 1),
        9 if !x.faults.is_empty() => {
            let i = pick(rng, x.faults.len());
            match rng.next() % 4 {
                0 => x.faults[i].signature[pick(rng, 32)] ^= 1,
                1 => x.faults[i].key = keys[pick(rng, keys.len())],
                2 => x.faults[i].valid = !x.faults[i].valid,
                _ => x.faults[i].target = targets[pick(rng, targets.len())],
            }
        }
        10 if x.faults.len() >= 2 => x.faults.swap(0, 1),
        11 if !x.faults.is_empty() => {
            x.faults.remove(pick(rng, x.faults.len()));
        }
        12 => {
            let k = if !x.culprits.is_empty() {
                x.culprits[0].key
            } else if !x.faults.is_empty() {
                x.faults[0].key
            } else {
                keys[0]
            };
            sets[3].push(k);
        }
        13 => {
            let n = 17 + (rng.next() % 2) as usize;
            match rng.next() % 3 {
                0 => {
                    while x.verdicts.len() < n {
                        x.verdicts.push(Verdict { target: targets[0], age: 0, votes: vec![] });
                    }
                }
                1 => {
                    while x.culprits.len() < n {
                        x.culprits.push(Culprit { target: targets[0], key: keys[0], signature: [0; 64] });
                    }
                }
                _ => {
                    while x.faults.len() < n {
                        x.faults.push(Fault { target: targets[0], valid: false, key: keys[0], signature: [0; 64] });
                    }
                }
            }
        }
        _ => {}
    }
}

/// `disp <E> <slot> <active> <previous> <good> <bad> <wonky> <offenders> <|rho|> <verdicts> <culprits> <faults> <out>`.
fn case(w: &mut impl Write, rng: &mut Lcg, targets: &[Hash], keys: &[Hash]) -> io::Result<()> {
    let epoch_len = if rng.next() % 16 == 0 { 0 } else { 1 + (rng.next() % 12) as u32 };
    let slot = (rng.next() % 120) as u32;
    let e = epoch_of(slot, epoch_len);
    let active: Vec<Hash> = (0..1 + pick(rng, 7)).map(|_| keys[pick(rng, keys.len())]).collect();
    let previous: Vec<Hash> = (0..1 + pick(rng, 7)).map(|_| keys[pick(rng, keys.len())]).collect();
    let mut sets: [Vec<Hash>; 4] = [
        subset(rng, targets, 3),
        subset(rng, targets, 3),
        subset(rng, targets, 3),
        subset(rng, keys, 3),
    ];
    let judged: Vec<Hash> = sets[0].iter().chain(sets[1].iter()).chain(sets[2].iter()).cloned().collect();
    let fresh: Vec<Hash> = targets.iter().filter(|t| !judged.contains(t)).cloned().collect();
    let vtargets = if fresh.is_empty() { vec![] } else { subset(rng, &fresh, 5) };
    let mut x = Disputes { verdicts: vec![], culprits: vec![], faults: vec![] };
    let candidates: Vec<Hash> = {
        let mut v: Vec<Hash> = previous.iter().chain(active.iter()).filter(|k| !sets[3].contains(k)).cloned().collect();
        v.sort();
        v.dedup();
        v
    };
    for t in &vtargets {
        let age = if e > 0 && rng.next() % 2 == 0 { e - 1 } else { e };
        let ks = if age == e { &active } else { &previous };
        let n = ks.len();
        let count = 2 * n / 3 + 1;
        let mut idx: Vec<usize> = (0..n).collect();
        while idx.len() > count {
            idx.remove(pick(rng, idx.len()));
        }
        let outcome = rng.next() % 3;
        let nvalid = match outcome {
            0 => count,
            1 => 0,
            _ => n / 3,
        };
        let votes: Vec<Judgment> = idx
            .iter()
            .enumerate()
            .map(|(p, &i)| {
                let valid = p < nvalid;
                Judgment { valid, index: i as u16, signature: sign(&ks[i], &vote_message(valid, t)) }
            })
            .collect();
        x.verdicts.push(Verdict { target: *t, age, votes });
        if !candidates.is_empty() {
            if outcome == 0 && nvalid != 0 {
                let k = candidates[pick(rng, candidates.len())];
                if !x.faults.iter().any(|f| f.key == k) {
                    x.faults.push(Fault { target: *t, valid: false, key: k, signature: sign(&k, &vote_message(false, t)) });
                }
            } else if outcome == 1 || nvalid == 0 {
                let k = candidates[pick(rng, candidates.len())];
                if !x.culprits.iter().any(|c| c.key == k) {
                    x.culprits.push(Culprit { target: *t, key: k, signature: sign(&k, &guarantee_message(t)) });
                }
            }
        }
    }
    x.culprits.sort_by(|a, b| a.key.cmp(&b.key));
    x.faults.sort_by(|a, b| a.key.cmp(&b.key));
    if rng.next() % 5 != 0 {
        mutate(rng, &mut x, &mut sets, targets, keys);
    }
    for s in sets.iter_mut() {
        s.sort();
        s.dedup();
    }
    let psi = DisputesState {
        good: set_of(&sets[0]),
        bad: set_of(&sets[1]),
        wonky: set_of(&sets[2]),
        offenders: set_of(&sets[3]),
    };
    let rho_len = pick(rng, 4);
    let rho: Vec<Option<AvailAssignment>> = (0..rho_len).map(|_| None).collect();
    let line = format!(
        "disp {epoch_len} {slot} {} {} {} {} {} {} {rho_len} {} {} {}",
        hashes_s(&active),
        hashes_s(&previous),
        hashes_s(&sets[0]),
        hashes_s(&sets[1]),
        hashes_s(&sets[2]),
        hashes_s(&sets[3]),
        verdicts_s(&x.verdicts),
        culprits_s(&x.culprits),
        faults_s(&x.faults)
    );
    let out = match disputes_transition::<NoHash, ToySig>(epoch_len, slot, &active, &previous, &psi, rho, &x) {
        Err(e) => format!("err:{}", err_index(&e)),
        Ok(o) => format!(
            "ok:{};{};{};{};{};{}",
            hashes_s(o.state.good.as_slice()),
            hashes_s(o.state.bad.as_slice()),
            hashes_s(o.state.wonky.as_slice()),
            hashes_s(o.state.offenders.as_slice()),
            hashes_s(&o.offenders_mark),
            o.assignments.iter().filter(|a| a.is_none()).count()
        ),
    };
    writeln!(w, "{line} {out}")
}

/// All disputes cases; `n` is the per-function case budget of `main`.
pub fn cases(w: &mut impl Write, rng: &mut Lcg, n: usize) -> io::Result<()> {
    let mut alphabet = |k: usize| -> Vec<Hash> {
        (0..k)
            .map(|_| {
                let mut h = [0u8; 32];
                for b in h.iter_mut() {
                    *b = rng.next() as u8;
                }
                h
            })
            .collect()
    };
    let targets = alphabet(6);
    let keys = alphabet(8);
    for _ in 0..n / 10 {
        case(w, rng, &targets, &keys)?;
    }
    Ok(())
}
