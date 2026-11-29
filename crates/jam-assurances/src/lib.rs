//! Package availability assurances (GP v0.8.1 §11.2), as jam-lean's `JAM.assurances`
//! (`JAM/Assurances.lean`): the assurances extrinsic $\mathbf{E}_A$ is checked, then the newly
//! available reports $\mathbf{R}$ and the assignments $\rho$ after assurances are computed.
//!
//! The errors and their order are jam-lean's: each assurance in turn, the assurer index's range,
//! the strict order of assurers, the signature, then the bits. Cryptography is a parameter: Ed25519
//! through [`EdVerify`], Blake2b-256 through jam-shuffle's [`Hasher`].
//!
//! Style: no `unsafe`, plain `while` loops, no iterator chains, no `dyn`.

use jam_codec::{Encode, WorkReport};
use jam_ed25519::EdVerify;
use jam_shuffle::Hasher;

/// An Ed25519 validator signature in a guarantee's credential.
pub struct Credential {
    /// $v$, the validator index.
    pub validator: u16,
    /// $s$, the signature.
    pub signature: [u8; 64],
}

/// A guarantee $(r, t, \mathbf{a})$ (GP eq. `guaranteesextrinsic`; jam-lean `Guarantee`).
pub struct Guarantee {
    /// $r$, the work report.
    pub report: WorkReport,
    /// $t$, the timeslot.
    pub slot: u32,
    /// $\mathbf{a}$, the credential.
    pub credential: Vec<Credential>,
}

/// An availability assignment $(g, t)$ (GP eq. `reportingstate`; jam-lean `AvailAssignment`).
pub struct AvailAssignment {
    /// $g$, the guarantee.
    pub guarantee: Guarantee,
    /// $t$, the timeslot at which it was reported.
    pub time: u32,
}

/// An assurance (GP v0.8.1 eq. `xtassurances`; jam-lean `Assurance`).
pub struct Assurance {
    /// $f$, the availability bit field.
    pub bitfield: Vec<bool>,
    /// $v$, the assurer's validator index.
    pub assurer: u16,
    /// $s$, the signature.
    pub signature: [u8; 64],
}

/// What the transition reads besides $\rho$ and $\mathbf{E}_A$ (jam-lean `AssurancesInput`).
pub struct AssurancesInput {
    /// $\mathbf{H}_T$.
    pub slot: u32,
    /// $\mathbf{H}_P$.
    pub parent: [u8; 32],
    /// $(\kappa_v)_e$.
    pub active_ed: Vec<[u8; 32]>,
    /// $|\kappa'|$.
    pub post_active_count: u32,
}

/// Why an assurances extrinsic is invalid (jam-lean `AssurancesError`, the vectors' names).
pub enum AssurancesError {
    BadValidatorIndex,
    CoreNotEngaged,
    BadSignature,
    NotSortedOrUniqueAssurers,
}

/// $\mathsf{X}_A$ = `$jam_available` (the octets of "jam_available").
pub const X_AVAILABLE: [u8; 13] = [106, 97, 109, 95, 97, 118, 97, 105, 108, 97, 98, 108, 101];

/// Appends the octets of `s` to `v`.
fn push_all(v: &mut Vec<u8>, s: &[u8]) {
    let mut i = 0;
    while i < s.len() {
        v.push(s[i]);
        i += 1;
    }
}

/// `bs[i]`, or false past the end (jam-lean `getD i false`).
fn bit_at(bs: &[bool], i: usize) -> bool {
    if i < bs.len() {
        bs[i]
    } else {
        false
    }
}

/// Octet `k` of $\mathcal{E}$(bits): bit $i$ is `bs[8k + i]` (jam-lean `Codec.bits`).
fn bits_octet(bs: &[bool], k: usize) -> u8 {
    let mut acc: u8 = 0;
    let mut i = 0;
    let mut w: u8 = 1;
    while i < 8 {
        if bit_at(bs, 8 * k + i) {
            acc += w;
        }
        if i < 7 {
            w *= 2;
        }
        i += 1;
    }
    acc
}

/// Appends $\mathcal{E}$ of a bit sequence: $\lceil |bs| / 8 \rceil$ octets, least significant bit first.
fn push_bits(v: &mut Vec<u8>, bs: &[bool]) {
    let n = bs.len() / 8 + if bs.len() % 8 == 0 { 0 } else { 1 };
    let mut k = 0;
    while k < n {
        v.push(bits_octet(bs, k));
        k += 1;
    }
}

/// $\mathsf{X}_A \frown \mathcal{H}(\mathcal{E}(\mathbf{H}_P, f))$ (GP eq. `assurancesig`).
pub fn assurance_message<Hs: Hasher>(parent: &[u8; 32], bits: &[bool]) -> Vec<u8> {
    let mut e: Vec<u8> = Vec::new();
    push_all(&mut e, parent);
    push_bits(&mut e, bits);
    let h = Hs::hash256(&e);
    let mut m: Vec<u8> = Vec::new();
    push_all(&mut m, &X_AVAILABLE);
    push_all(&mut m, &h);
    m
}

/// Some set bit of `a`'s field is on a core with no assignment in $\rho$.
fn bits_on_empty_core(rho: &[Option<AvailAssignment>], bits: &[bool]) -> bool {
    let mut c = 0;
    while c < rho.len() {
        let b = bit_at(bits, c);
        let empty = rho[c].is_none();
        if b && empty {
            return true;
        }
        c += 1;
    }
    false
}

/// One assurance's conditions (jam-lean `checkAssurance`); `prev` is the previous assurer.
pub fn check_assurance<Hs: Hasher, E: EdVerify>(
    i: &AssurancesInput,
    rho: &[Option<AvailAssignment>],
    prev: Option<u16>,
    a: &Assurance,
) -> Result<(), AssurancesError> {
    if (a.assurer as usize) >= i.active_ed.len() {
        return Err(AssurancesError::BadValidatorIndex);
    }
    match prev {
        Some(p) => {
            if p >= a.assurer {
                return Err(AssurancesError::NotSortedOrUniqueAssurers);
            }
        }
        None => {}
    }
    let m = assurance_message::<Hs>(&i.parent, &a.bitfield);
    if !E::ed_verify(&i.active_ed[a.assurer as usize], &m, &a.signature) {
        return Err(AssurancesError::BadSignature);
    }
    if bits_on_empty_core(rho, &a.bitfield) {
        return Err(AssurancesError::CoreNotEngaged);
    }
    Ok(())
}

/// Checks every assurance in turn.
fn check_all<Hs: Hasher, E: EdVerify>(
    i: &AssurancesInput,
    rho: &[Option<AvailAssignment>],
    xs: &[Assurance],
) -> Result<(), AssurancesError> {
    let mut prev: Option<u16> = None;
    let mut j = 0;
    while j < xs.len() {
        match check_assurance::<Hs, E>(i, rho, prev, &xs[j]) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        prev = Some(xs[j].assurer);
        j += 1;
    }
    Ok(())
}

/// Bit `c` of the assurance's field.
fn assured(a: &Assurance, c: usize) -> bool {
    bit_at(&a.bitfield, c)
}

/// The number of assurances with bit `c` set.
fn count(xs: &[Assurance], c: usize) -> u64 {
    let mut n: u64 = 0;
    let mut j = 0;
    while j < xs.len() {
        if assured(&xs[j], c) {
            n += 1;
        }
        j += 1;
    }
    n
}

/// Core `c` is assured by more than two thirds of $|\kappa|$.
fn available(xs: &[Assurance], c: usize, validators: usize) -> bool {
    3 * count(xs, c) > 2 * (validators as u64)
}

/// $\mathcal{E}(r)$.
fn encoding(r: &WorkReport) -> Vec<u8> {
    let mut v: Vec<u8> = Vec::new();
    r.encode(&mut v);
    v
}

/// Two octet sequences are equal.
fn bytes_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// `e` is one of `es`.
fn contains_bytes(es: &[Vec<u8>], e: &[u8]) -> bool {
    let mut j = 0;
    while j < es.len() {
        if bytes_eq(&es[j], e) {
            return true;
        }
        j += 1;
    }
    false
}

/// The encodings of the reports in $\mathbf{R}$, in core order.
fn available_encodings(rho: &[Option<AvailAssignment>], xs: &[Assurance], validators: usize) -> Vec<Vec<u8>> {
    let mut es: Vec<Vec<u8>> = Vec::new();
    let mut c = 0;
    while c < rho.len() {
        if available(xs, c, validators) {
            match &rho[c] {
                Some(p) => es.push(encoding(&p.guarantee.report)),
                None => {}
            }
        }
        c += 1;
    }
    es
}

/// The assurances transition (jam-lean `assurances`): check $\mathbf{E}_A$, then give $\mathbf{R}$ (the
/// reports of the cores, in core order, that more than two thirds of $|\kappa|$ assure) and $\rho$
/// after assurances, which clears a core when its report is in $\mathbf{R}$ (compared by encoding), it
/// timed out ($\mathbf{H}_T \ge t + \mathsf{U}$) or $|\kappa| \ne |\kappa'|$. `timeout` is $\mathsf{U}$.
pub fn assurances<Hs: Hasher, E: EdVerify>(
    timeout: u32,
    i: &AssurancesInput,
    rho: Vec<Option<AvailAssignment>>,
    xs: &[Assurance],
) -> Result<(Vec<WorkReport>, Vec<Option<AvailAssignment>>), AssurancesError> {
    match check_all::<Hs, E>(i, &rho, xs) {
        Ok(()) => {}
        Err(e) => return Err(e),
    }
    let validators = i.active_ed.len();
    let es = available_encodings(&rho, xs, validators);
    let changed = validators as u64 != i.post_active_count as u64;
    let mut rho = rho;
    let mut r: Vec<WorkReport> = Vec::new();
    let mut out: Vec<Option<AvailAssignment>> = Vec::new();
    let mut c = 0;
    while c < rho.len() {
        let entry = core::mem::replace(&mut rho[c], None);
        match entry {
            None => out.push(None),
            Some(p) => {
                if available(xs, c, validators) {
                    r.push(p.guarantee.report);
                    out.push(None);
                } else if contains_bytes(&es, &encoding(&p.guarantee.report))
                    || i.slot as u64 >= p.time as u64 + timeout as u64
                    || changed
                {
                    out.push(None);
                } else {
                    out.push(Some(p));
                }
            }
        }
        c += 1;
    }
    Ok((r, out))
}
