//! Disputes, verdicts and judgments (GP v0.8.1 §10), as jam-lean's `JAM.disputesTransition`
//! (`JAM/Disputes.lean`): the disputes extrinsic $\mathbf{E}_D$ is checked against $\tau$, $\kappa$, $\lambda$
//! and $\psi$, giving $\psi'$, the cleared assignments $\rho^\ddagger$ and the offenders marker $\mathbf{H}_O$.
//!
//! The errors and their order are jam-lean's: the three length bounds; the verdicts' order, then
//! each verdict (its age, its judgments' order, the vote count, each judgment's index and signature,
//! that the report is not already judged, the vote split); the culprits' order, then each culprit
//! (its verdict is bad, its key, its signature); the same for the faults; and last that every good
//! verdict has a fault. Cryptography is a parameter: Ed25519 through [`EdVerify`], Blake2b-256 (for
//! $\mathcal{H}(\mathcal{E}(r))$ of an assigned report) through jam-shuffle's [`Hasher`].
//!
//! Style: no `unsafe`, plain `while` loops, no iterator chains, no `dyn`.

#![forbid(unsafe_code)]

use core::cmp::Ordering;
use jam_codec::{AvailAssignment, Encode, Hash};
use jam_collections::{Key, SortedSet};
use jam_ed25519::EdVerify;
use jam_shuffle::Hasher;

/// A judgment $(v, i, s)$: validity, judge index, signature.
pub struct Judgment {
    pub valid: bool,
    pub index: u16,
    pub signature: [u8; 64],
}

/// A verdict $(r, a, \mathbf{j})$: report hash, epoch index, judgments.
pub struct Verdict {
    pub target: Hash,
    pub age: u32,
    pub votes: Vec<Judgment>,
}

/// A culprit $(r, f, s)$: report hash, offender's Ed25519 key, signature.
pub struct Culprit {
    pub target: Hash,
    pub key: Hash,
    pub signature: [u8; 64],
}

/// A fault $(r, v, f, s)$: report hash, validity, offender's Ed25519 key, signature.
pub struct Fault {
    pub target: Hash,
    pub valid: bool,
    pub key: Hash,
    pub signature: [u8; 64],
}

/// The disputes extrinsic $\mathbf{E}_D = (\mathbf{E}_V, \mathbf{E}_C, \mathbf{E}_F)$.
pub struct Disputes {
    pub verdicts: Vec<Verdict>,
    pub culprits: Vec<Culprit>,
    pub faults: Vec<Fault>,
}

/// The disputes state $\psi = (\psi_G, \psi_B, \psi_W, \psi_O)$.
pub struct DisputesState {
    pub good: SortedSet<Hash>,
    pub bad: SortedSet<Hash>,
    pub wonky: SortedSet<Hash>,
    pub offenders: SortedSet<Hash>,
}

/// Why a disputes extrinsic is invalid (jam-lean `DisputesError`, the vectors' names).
pub enum DisputesError {
    AlreadyJudged,
    BadVoteSplit,
    VerdictsNotSortedUnique,
    JudgementsNotSortedUnique,
    CulpritsNotSortedUnique,
    FaultsNotSortedUnique,
    NotEnoughFaults,
    CulpritsVerdictNotBad,
    FaultVerdictWrong,
    OffenderAlreadyReported,
    BadJudgementAge,
    BadValidatorIndex,
    BadSignature,
    BadGuarantorKey,
    BadAuditorKey,
    BadVotesCount,
    TooManyVerdicts,
    TooManyCulprits,
    TooManyFaults,
}

/// A verdict's outcome: good, bad or wonky.
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(PartialEq, Debug))]
pub enum Outcome {
    Good,
    Bad,
    Wonky,
}

/// Whether two outcomes are the same.
pub fn same_outcome(a: Outcome, b: Outcome) -> bool {
    match (a, b) {
        (Outcome::Good, Outcome::Good) => true,
        (Outcome::Bad, Outcome::Bad) => true,
        (Outcome::Wonky, Outcome::Wonky) => true,
        _ => false,
    }
}

/// The result of the transition: $\psi'$, $\rho^\ddagger$ and $\mathbf{H}_O$.
pub struct DisputesOutput {
    pub state: DisputesState,
    pub assignments: Vec<Option<AvailAssignment>>,
    pub offenders_mark: Vec<Hash>,
}

/// $\mathsf{N}_V$ and $\mathsf{N}_O$: at most 16 verdicts, culprits and faults.
pub const MAX_VERDICTS: usize = 16;
pub const MAX_OFFENSES: usize = 16;

/// $\mathsf{X}_V$ = `$jam_valid`, $\mathsf{X}_I$ = `$jam_invalid`, $\mathsf{X}_G$ = `$jam_guarantee` (their octets).
pub const X_VALID: [u8; 9] = [106, 97, 109, 95, 118, 97, 108, 105, 100];
pub const X_INVALID: [u8; 11] = [106, 97, 109, 95, 105, 110, 118, 97, 108, 105, 100];
pub const X_GUARANTEE: [u8; 13] = [106, 97, 109, 95, 103, 117, 97, 114, 97, 110, 116, 101, 101];

/// Whether hash `a` is strictly below `b`.
fn hash_lt(a: &Hash, b: &Hash) -> bool {
    match a.key_cmp(b) {
        Ordering::Less => true,
        _ => false,
    }
}

/// Whether two hashes are equal.
fn hash_eq(a: &Hash, b: &Hash) -> bool {
    match a.key_cmp(b) {
        Ordering::Equal => true,
        _ => false,
    }
}

/// Whether `h` is one of `s`.
fn in_slice(s: &[Hash], h: &Hash) -> bool {
    let mut i = 0;
    while i < s.len() {
        if hash_eq(&s[i], h) {
            return true;
        }
        i += 1;
    }
    false
}

/// $\mathsf{X}_v \frown r$: $\mathsf{X}_V$ for a valid vote, $\mathsf{X}_I$ otherwise.
pub fn vote_message(valid: bool, r: &Hash) -> Vec<u8> {
    let mut m: Vec<u8> = Vec::new();
    if valid {
        m.extend_from_slice(&X_VALID);
    } else {
        m.extend_from_slice(&X_INVALID);
    }
    m.extend_from_slice(r);
    m
}

/// $\mathsf{X}_G \frown r$.
pub fn guarantee_message(r: &Hash) -> Vec<u8> {
    let mut m: Vec<u8> = Vec::new();
    m.extend_from_slice(&X_GUARANTEE);
    m.extend_from_slice(r);
    m
}

/// $\lfloor \tau / \mathsf{E} \rfloor$ on naturals (division by 0 gives 0).
pub fn epoch_of(slot: u32, epoch_len: u32) -> u32 {
    if epoch_len == 0 {
        0
    } else {
        slot / epoch_len
    }
}

/// $V(a, \mathbf{j})$ for $|\mathbf{k}|$ = `k` judges: good when the positive judgments number
/// $\lfloor 2k/3 \rfloor + 1$, bad when none, wonky when $\lfloor k/3 \rfloor$, else undefined.
pub fn verdict_outcome(k: usize, votes: &[Judgment]) -> Option<Outcome> {
    let mut t: usize = 0;
    let mut i = 0;
    while i < votes.len() {
        if votes[i].valid {
            t += 1;
        }
        i += 1;
    }
    if t == 2 * (k / 3) + (2 * (k % 3)) / 3 + 1 {
        Some(Outcome::Good)
    } else if t == 0 {
        Some(Outcome::Bad)
    } else if t == k / 3 {
        Some(Outcome::Wonky)
    } else {
        None
    }
}

/// The judges' keys are strictly ascending by index.
fn votes_ordered(votes: &[Judgment]) -> bool {
    let mut i = 1;
    while i < votes.len() {
        if votes[i - 1].index >= votes[i].index {
            return false;
        }
        i += 1;
    }
    true
}

/// Each judgment's index is below $|\mathbf{k}|$ and its signature is valid.
fn check_votes<E: EdVerify>(keys: &[Hash], v: &Verdict) -> Result<(), DisputesError> {
    let mut i = 0;
    while i < v.votes.len() {
        let j = &v.votes[i];
        if (j.index as usize) >= keys.len() {
            return Err(DisputesError::BadValidatorIndex);
        }
        if !E::ed_verify(&keys[j.index as usize], &vote_message(j.valid, &v.target), &j.signature) {
            return Err(DisputesError::BadSignature);
        }
        i += 1;
    }
    Ok(())
}

/// The conditions on one verdict (jam-lean `checkVerdict`).
#[allow(clippy::too_many_arguments)]
pub fn check_verdict<E: EdVerify>(
    epoch_len: u32,
    slot: u32,
    active_ed: &[Hash],
    previous_ed: &[Hash],
    psi: &DisputesState,
    v: &Verdict,
) -> Result<(), DisputesError> {
    let e = epoch_of(slot, epoch_len) as u64;
    let age = v.age as u64;
    if !(age == e || age + 1 == e) {
        return Err(DisputesError::BadJudgementAge);
    }
    if !votes_ordered(&v.votes) {
        return Err(DisputesError::JudgementsNotSortedUnique);
    }
    let keys = if age == e { active_ed } else { previous_ed };
    if v.votes.len() != 2 * (keys.len() / 3) + (2 * (keys.len() % 3)) / 3 + 1 {
        return Err(DisputesError::BadVotesCount);
    }
    match check_votes::<E>(keys, v) {
        Ok(()) => {}
        Err(err) => return Err(err),
    }
    if psi.good.contains(&v.target) || psi.bad.contains(&v.target) || psi.wonky.contains(&v.target) {
        return Err(DisputesError::AlreadyJudged);
    }
    if verdict_outcome(keys.len(), &v.votes).is_none() {
        return Err(DisputesError::BadVoteSplit);
    }
    Ok(())
}

/// The verdicts are strictly ascending by report hash.
fn verdicts_ordered(vs: &[Verdict]) -> bool {
    let mut i = 1;
    while i < vs.len() {
        if !hash_lt(&vs[i - 1].target, &vs[i].target) {
            return false;
        }
        i += 1;
    }
    true
}

/// The culprits are strictly ascending by key.
fn culprits_ordered(cs: &[Culprit]) -> bool {
    let mut i = 1;
    while i < cs.len() {
        if !hash_lt(&cs[i - 1].key, &cs[i].key) {
            return false;
        }
        i += 1;
    }
    true
}

/// The faults are strictly ascending by key.
fn faults_ordered(fs: &[Fault]) -> bool {
    let mut i = 1;
    while i < fs.len() {
        if !hash_lt(&fs[i - 1].key, &fs[i].key) {
            return false;
        }
        i += 1;
    }
    true
}

/// Every verdict's conditions, in order.
fn check_verdicts<E: EdVerify>(
    epoch_len: u32,
    slot: u32,
    active_ed: &[Hash],
    previous_ed: &[Hash],
    psi: &DisputesState,
    vs: &[Verdict],
) -> Result<(), DisputesError> {
    let mut i = 0;
    while i < vs.len() {
        match check_verdict::<E>(epoch_len, slot, active_ed, previous_ed, psi, &vs[i]) {
            Ok(()) => {}
            Err(err) => return Err(err),
        }
        i += 1;
    }
    Ok(())
}

/// $\mathbf{v}$ (GP eq. `verdicts`): each verdict's report hash and outcome; `None` if some outcome is
/// undefined (which `check_verdict` has already rejected).
pub fn verdicts(
    epoch_len: u32,
    slot: u32,
    active_ed: &[Hash],
    previous_ed: &[Hash],
    vs: &[Verdict],
) -> Option<Vec<(Hash, Outcome)>> {
    let e = epoch_of(slot, epoch_len);
    let mut out: Vec<(Hash, Outcome)> = Vec::new();
    let mut i = 0;
    while i < vs.len() {
        let keys = if vs[i].age == e { active_ed } else { previous_ed };
        match verdict_outcome(keys.len(), &vs[i].votes) {
            None => return None,
            Some(o) => out.push((vs[i].target, o)),
        }
        i += 1;
    }
    Some(out)
}

/// `s` with each report hash of outcome `o` in `v` added.
fn add_judged(s: &SortedSet<Hash>, v: &[(Hash, Outcome)], o: Outcome) -> SortedSet<Hash> {
    let mut out = SortedSet::empty();
    let mut i = 0;
    while i < s.as_slice().len() {
        out.insert(s.as_slice()[i]);
        i += 1;
    }
    let mut j = 0;
    while j < v.len() {
        if same_outcome(v[j].1, o) {
            out.insert(v[j].0);
        }
        j += 1;
    }
    out
}

/// $\psi'_O$: $\psi_O$ with the culprits' and the faults' keys added.
fn add_offenders(s: &SortedSet<Hash>, x: &Disputes) -> SortedSet<Hash> {
    let mut out = SortedSet::empty();
    let mut i = 0;
    while i < s.as_slice().len() {
        out.insert(s.as_slice()[i]);
        i += 1;
    }
    let mut c = 0;
    while c < x.culprits.len() {
        out.insert(x.culprits[c].key);
        c += 1;
    }
    let mut f = 0;
    while f < x.faults.len() {
        out.insert(x.faults[f].key);
        f += 1;
    }
    out
}

/// $\psi'$ (GP eqs. `goodsetdef`–`offendersdef`).
pub fn posterior(psi: &DisputesState, v: &[(Hash, Outcome)], x: &Disputes) -> DisputesState {
    DisputesState {
        good: add_judged(&psi.good, v, Outcome::Good),
        bad: add_judged(&psi.bad, v, Outcome::Bad),
        wonky: add_judged(&psi.wonky, v, Outcome::Wonky),
        offenders: add_offenders(&psi.offenders, x),
    }
}

/// $f \in \mathbf{k}$, $\mathbf{k} = \{i_e \mid i \in \lambda \cup \kappa\} \setminus \psi_O$.
pub fn is_offence_key(active_ed: &[Hash], previous_ed: &[Hash], psi: &DisputesState, f: &Hash) -> bool {
    (in_slice(previous_ed, f) || in_slice(active_ed, f)) && !psi.offenders.contains(f)
}

/// The error for a key outside $\mathbf{k}$: already an offender if in $\psi_O$, else `e`.
fn offence_key_error(psi: &DisputesState, f: &Hash, e: DisputesError) -> DisputesError {
    if psi.offenders.contains(f) {
        DisputesError::OffenderAlreadyReported
    } else {
        e
    }
}

/// Each culprit's conditions, in order: its verdict is bad, its key is in $\mathbf{k}$, its signature.
fn check_culprits<E: EdVerify>(
    active_ed: &[Hash],
    previous_ed: &[Hash],
    psi: &DisputesState,
    post: &DisputesState,
    cs: &[Culprit],
) -> Result<(), DisputesError> {
    let mut i = 0;
    while i < cs.len() {
        let c = &cs[i];
        if !post.bad.contains(&c.target) {
            return Err(DisputesError::CulpritsVerdictNotBad);
        }
        if !is_offence_key(active_ed, previous_ed, psi, &c.key) {
            return Err(offence_key_error(psi, &c.key, DisputesError::BadGuarantorKey));
        }
        if !E::ed_verify(&c.key, &guarantee_message(&c.target), &c.signature) {
            return Err(DisputesError::BadSignature);
        }
        i += 1;
    }
    Ok(())
}

/// Each fault's conditions, in order: $r \in \psi'_B \Leftrightarrow r \notin \psi'_G \Leftrightarrow v$, its key
/// is in $\mathbf{k}$, its signature.
fn check_faults<E: EdVerify>(
    active_ed: &[Hash],
    previous_ed: &[Hash],
    psi: &DisputesState,
    post: &DisputesState,
    fs: &[Fault],
) -> Result<(), DisputesError> {
    let mut i = 0;
    while i < fs.len() {
        let f = &fs[i];
        let in_bad = post.bad.contains(&f.target);
        let not_good = !post.good.contains(&f.target);
        if !(in_bad == not_good && not_good == f.valid) {
            return Err(DisputesError::FaultVerdictWrong);
        }
        if !is_offence_key(active_ed, previous_ed, psi, &f.key) {
            return Err(offence_key_error(psi, &f.key, DisputesError::BadAuditorKey));
        }
        if !E::ed_verify(&f.key, &vote_message(f.valid, &f.target), &f.signature) {
            return Err(DisputesError::BadSignature);
        }
        i += 1;
    }
    Ok(())
}

/// Some fault is about report `r`.
fn has_fault(fs: &[Fault], r: &Hash) -> bool {
    let mut i = 0;
    while i < fs.len() {
        if hash_eq(&fs[i].target, r) {
            return true;
        }
        i += 1;
    }
    false
}

/// Every good verdict has a fault for its report.
fn enough_faults(v: &[(Hash, Outcome)], fs: &[Fault]) -> bool {
    let mut i = 0;
    while i < v.len() {
        if same_outcome(v[i].1, Outcome::Good) && !has_fault(fs, &v[i].0) {
            return false;
        }
        i += 1;
    }
    true
}

/// Some verdict on `h` is bad or wonky.
fn negative(v: &[(Hash, Outcome)], h: &Hash) -> bool {
    let mut i = 0;
    while i < v.len() {
        if hash_eq(&v[i].0, h) && (same_outcome(v[i].1, Outcome::Bad) || same_outcome(v[i].1, Outcome::Wonky)) {
            return true;
        }
        i += 1;
    }
    false
}

/// $\rho^\ddagger$ (GP eq. `removenonpositive`): each core whose report's hash $\mathcal{H}(\mathcal{E}(r))$ has a
/// bad or wonky verdict is cleared.
pub fn clear_non_positive<Hs: Hasher>(
    rho: Vec<Option<AvailAssignment>>,
    v: &[(Hash, Outcome)],
) -> Vec<Option<AvailAssignment>> {
    let mut rho = rho;
    let mut out: Vec<Option<AvailAssignment>> = Vec::new();
    let mut c = 0;
    while c < rho.len() {
        let entry = core::mem::replace(&mut rho[c], None);
        match entry {
            None => out.push(None),
            Some(a) => {
                let mut e: Vec<u8> = Vec::new();
                a.guarantee.report.encode(&mut e);
                let h = Hs::hash256(&e);
                if negative(v, &h) {
                    out.push(None);
                } else {
                    out.push(Some(a));
                }
            }
        }
        c += 1;
    }
    out
}

/// $\mathbf{H}_O$: the culprits' keys, then the faults' keys.
pub fn offenders_mark(x: &Disputes) -> Vec<Hash> {
    let mut m: Vec<Hash> = Vec::new();
    let mut c = 0;
    while c < x.culprits.len() {
        m.push(x.culprits[c].key);
        c += 1;
    }
    let mut f = 0;
    while f < x.faults.len() {
        m.push(x.faults[f].key);
        f += 1;
    }
    m
}

/// The disputes transition (jam-lean `disputesTransition`), for epochs of `epoch_len` slots, at prior
/// timeslot `slot`, with the active and previous validators' Ed25519 keys.
#[allow(clippy::too_many_arguments)]
pub fn disputes_transition<Hs: Hasher, E: EdVerify>(
    epoch_len: u32,
    slot: u32,
    active_ed: &[Hash],
    previous_ed: &[Hash],
    psi: &DisputesState,
    rho: Vec<Option<AvailAssignment>>,
    x: &Disputes,
) -> Result<DisputesOutput, DisputesError> {
    if x.verdicts.len() > MAX_VERDICTS {
        return Err(DisputesError::TooManyVerdicts);
    }
    if x.culprits.len() > MAX_OFFENSES {
        return Err(DisputesError::TooManyCulprits);
    }
    if x.faults.len() > MAX_OFFENSES {
        return Err(DisputesError::TooManyFaults);
    }
    if !verdicts_ordered(&x.verdicts) {
        return Err(DisputesError::VerdictsNotSortedUnique);
    }
    match check_verdicts::<E>(epoch_len, slot, active_ed, previous_ed, psi, &x.verdicts) {
        Ok(()) => {}
        Err(err) => return Err(err),
    }
    let v = match verdicts(epoch_len, slot, active_ed, previous_ed, &x.verdicts) {
        Some(v) => v,
        None => return Err(DisputesError::BadVoteSplit),
    };
    let post = posterior(psi, &v, x);
    if !culprits_ordered(&x.culprits) {
        return Err(DisputesError::CulpritsNotSortedUnique);
    }
    match check_culprits::<E>(active_ed, previous_ed, psi, &post, &x.culprits) {
        Ok(()) => {}
        Err(err) => return Err(err),
    }
    if !faults_ordered(&x.faults) {
        return Err(DisputesError::FaultsNotSortedUnique);
    }
    match check_faults::<E>(active_ed, previous_ed, psi, &post, &x.faults) {
        Ok(()) => {}
        Err(err) => return Err(err),
    }
    if !enough_faults(&v, &x.faults) {
        return Err(DisputesError::NotEnoughFaults);
    }
    Ok(DisputesOutput {
        state: post,
        assignments: clear_non_positive::<Hs>(rho, &v),
        offenders_mark: offenders_mark(x),
    })
}

#[cfg(test)]
mod tests;
