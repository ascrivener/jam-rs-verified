//! Differential cases for `jam_safrole` (GP §6). Each line is checked by the `saf` and `sealv` arms
//! of `lean/DiffTest/JamSafrole.lean`.
//!
//! The Bandersnatch primitives are a deterministic toy, implemented identically on the Lean side as
//! a `JAM.Crypto` (run through `Bridge.modelVrf` / `Bridge.modelRing`): ring verification fails for
//! about one proof in seven, so every error path occurs. Keys, hashes and proofs are expanded from
//! one-octet seeds by fixed rules (`key`, `hash`, `proof`), so lines stay short; outputs list
//! validator keys by their position in the input (`n` for the null key).

use std::io::{self, Write};

use jam_codec::{Hash, Ticket, TicketProof, ValidatorKey};
use jam_safrole::{
    safrole, seal_valid, BsRing, BsVrf, Params, SafroleError, SafroleInput, SafroleState, SealKeys,
};
use jam_shuffle::Hasher;

use crate::{hex, Lcg};

struct Blake;
impl Hasher for Blake {
    fn hash256(m: &[u8]) -> [u8; 32] {
        use blake2::Digest;
        blake2::Blake2b::<blake2::digest::consts::U32>::digest(m).into()
    }
}

struct ToyVrf;
impl BsVrf for ToyVrf {
    fn bs_verify(key: &[u8], ctx: &[u8], msg: &[u8], sig: &[u8]) -> bool {
        let k0 = key.first().copied().unwrap_or(0) as usize;
        let s0 = sig.first().copied().unwrap_or(0) as usize;
        (s0 + k0 + ctx.len() + msg.len()) % 5 != 0
    }
    fn bs_output(sig: &[u8]) -> [u8; 32] {
        let mut h = [0u8; 32];
        h.copy_from_slice(&sig[..32]);
        h
    }
}

struct ToyRing;
impl BsRing for ToyRing {
    fn ring_root(keys: &[[u8; 32]]) -> Vec<u8> {
        keys.iter().map(|k| k[0]).collect()
    }
    fn ring_verify(root: &[u8], ctx: &[u8], msg: &[u8], proof: &[u8]) -> bool {
        let p0 = proof.first().copied().unwrap_or(0) as usize;
        let c = ctx.last().copied().unwrap_or(0) as usize;
        (p0 + c + root.len() + msg.len()) % 7 != 0
    }
    fn ring_output(proof: &[u8]) -> [u8; 32] {
        let mut h = [0u8; 32];
        h.copy_from_slice(&proof[1..33]);
        h
    }
}

/// `hash(x)[j] = x + 7j` (mod 256).
fn hash(x: u8) -> Hash {
    let mut h = [0u8; 32];
    for (j, b) in h.iter_mut().enumerate() {
        *b = x.wrapping_add((j as u8).wrapping_mul(7));
    }
    h
}

/// `key(x)[j] = x·(j mod 256 | 1) + j` (mod 256).
fn key(x: u8) -> ValidatorKey {
    let mut k = [0u8; 336];
    for (j, b) in k.iter_mut().enumerate() {
        let jj = (j % 256) as u8;
        *b = x.wrapping_mul(jj | 1).wrapping_add(jj);
    }
    k
}

/// A ring proof whose first octet is `p0` and whose output is `hash(x)`.
fn proof(x: u8, p0: u8) -> [u8; 784] {
    let mut p = [0u8; 784];
    p[0] = p0;
    p[1..33].copy_from_slice(&hash(x));
    p
}

/// A signature whose output (first 32 octets) is `hash(x)`.
fn sig(x: u8) -> [u8; 96] {
    let mut s = [0u8; 96];
    s[..32].copy_from_slice(&hash(x));
    s
}

fn join<T>(xs: &[T], f: impl Fn(&T) -> String) -> String {
    if xs.is_empty() {
        "-".to_string()
    } else {
        xs.iter().map(f).collect::<Vec<_>>().join(",")
    }
}

fn seeds(rng: &mut Lcg, max_len: u64, alphabet: u64) -> Vec<u8> {
    (0..rng.next() % (max_len + 1))
        .map(|_| (rng.next() % alphabet) as u8)
        .collect()
}

/// A key's name: its index in `pool` (first match), `n` for the null key, `?` otherwise.
fn key_name(pool: &[ValidatorKey], k: &ValidatorKey) -> String {
    if *k == jam_safrole::null_key() {
        return "n".to_string();
    }
    match pool.iter().position(|p| p == k) {
        Some(i) => i.to_string(),
        None => "?".to_string(),
    }
}

fn ticket_s(t: &Ticket) -> String {
    format!("{}.{}", hex(&t.id), t.attempt)
}

fn seal_s(sk: &SealKeys) -> String {
    match sk {
        SealKeys::Tickets(t) => format!("T{}", join(t, ticket_s)),
        SealKeys::Keys(k) => format!("K{}", join(k, |h| hex(h))),
    }
}

fn err_index(e: &SafroleError) -> u8 {
    match e {
        SafroleError::BadSlot => 0,
        SafroleError::UnexpectedTicket => 1,
        SafroleError::BadTicketOrder => 2,
        SafroleError::BadTicketProof => 3,
        SafroleError::BadTicketAttempt => 4,
        SafroleError::DuplicateTicket => 5,
        SafroleError::UselessTicket => 6,
    }
}

fn seal_keys_in(rng: &mut Lcg, e: u32) -> (SealKeys, String) {
    if rng.next() % 2 == 0 {
        let t: Vec<(u8, u8)> = (0..e)
            .map(|_| ((rng.next() % 8) as u8, (rng.next() % 3) as u8))
            .collect();
        let s = join(&t, |(x, a)| format!("{x}.{a}"));
        (
            SealKeys::Tickets(
                t.iter()
                    .map(|&(x, a)| Ticket {
                        id: hash(x),
                        attempt: a,
                    })
                    .collect(),
            ),
            format!("T{s}"),
        )
    } else {
        let k = seeds(rng, e as u64, 8);
        let s = join(&k, |x| x.to_string());
        (
            SealKeys::Keys(k.iter().map(|&x| hash(x)).collect()),
            format!("K{s}"),
        )
    }
}

/// `saf <E> <Y> <K> <tau> <eta seeds> <prev> <active> <pending> <staging> <acc> <sealkeys>
/// <ring root seeds> <slot> <entropy> <proofs x.p0.a> <offenders k<x>|h<x>> <out>`.
fn saf_case(w: &mut impl Write, rng: &mut Lcg) -> io::Result<()> {
    let e = 1 + (rng.next() % 6) as u32;
    let y = if rng.next() % 3 == 0 {
        (rng.next() % (e as u64 + 1)) as u32
    } else {
        e
    };
    let k = if rng.next() % 5 == 0 {
        0
    } else {
        1 + (rng.next() % 3) as u32
    };
    let tau = (rng.next() % 30) as u32;
    let slot = match rng.next() % 6 {
        0 => tau.saturating_sub((rng.next() % 2) as u32),
        1 => tau + e * (1 + (rng.next() % 2) as u32),
        _ => tau + 1 + (rng.next() % 8) as u32,
    };
    let eta: Vec<u8> = (0..4).map(|_| (rng.next() % 256) as u8).collect();
    let kp = |rng: &mut Lcg| seeds(rng, 4, 16);
    let (prev, active, staging) = (kp(rng), kp(rng), kp(rng));
    let pending: Vec<u8> = if rng.next() % 6 == 0 {
        vec![]
    } else {
        (0..1 + rng.next() % 4)
            .map(|_| (rng.next() % 16) as u8)
            .collect()
    };
    let staging = if rng.next() % 6 == 0 { vec![] } else { staging };
    let acc_len = if rng.next() % 3 == 0 {
        e as u64
    } else {
        rng.next() % (e as u64 + 1)
    };
    let mut acc_ids: Vec<u8> = (0..acc_len).map(|_| (rng.next() % 24) as u8).collect();
    if rng.next() % 2 == 0 {
        acc_ids.sort();
        acc_ids.dedup();
    }
    let acc: Vec<(u8, u8)> = acc_ids
        .iter()
        .map(|&x| (x, (rng.next() % 3) as u8))
        .collect();
    let (sk, sk_s) = seal_keys_in(rng, e);
    let root = seeds(rng, 3, 256);
    let entropy = (rng.next() % 256) as u8;
    let mut px: Vec<u8> = if rng.next() % 3 == 0 {
        vec![]
    } else {
        (0..1 + rng.next() % 3)
            .map(|_| (rng.next() % 24) as u8)
            .collect()
    };
    if rng.next() % 3 != 0 {
        px.sort();
        px.dedup();
    }
    let proofs: Vec<(u8, u8, u8)> = px
        .iter()
        .map(|&x| {
            (
                x,
                (rng.next() % 256) as u8,
                if rng.next() % 8 == 0 {
                    9
                } else {
                    (rng.next() % 2) as u8
                },
            )
        })
        .collect();
    let offs: Vec<(bool, u8)> = (0..rng.next() % 3)
        .map(|_| (rng.next() % 2 == 0, (rng.next() % 16) as u8))
        .collect();
    let s = SafroleState {
        tau,
        eta: [hash(eta[0]), hash(eta[1]), hash(eta[2]), hash(eta[3])],
        prev: prev.iter().map(|&x| key(x)).collect(),
        active: active.iter().map(|&x| key(x)).collect(),
        pending: pending.iter().map(|&x| key(x)).collect(),
        staging: staging.iter().map(|&x| key(x)).collect(),
        accumulator: acc
            .iter()
            .map(|&(x, a)| Ticket {
                id: hash(x),
                attempt: a,
            })
            .collect(),
        seal_keys: sk,
        ring_root: root.clone(),
    };
    let i = SafroleInput {
        slot,
        entropy: hash(entropy),
        tickets: proofs
            .iter()
            .map(|&(x, p0, a)| TicketProof {
                attempt: a,
                proof: proof(x, p0),
            })
            .collect(),
        offenders: offs
            .iter()
            .map(|&(is_key, x)| {
                if is_key {
                    jam_safrole::key_ed(&key(x))
                } else {
                    hash(x)
                }
            })
            .collect(),
    };
    let mut pool: Vec<ValidatorKey> = Vec::new();
    for l in [&s.prev, &s.active, &s.pending, &s.staging] {
        pool.extend_from_slice(l);
    }
    let params = Params {
        epoch_len: e,
        tail_start: y,
        max_block_tickets: k,
    };
    let out = match safrole::<Blake, ToyVrf, ToyRing>(&params, s, &i) {
        Err(err) => format!("E{}", err_index(&err)),
        Ok((s2, o)) => {
            let em = match &o.epoch_mark {
                None => "-".to_string(),
                Some(m) => format!(
                    "{}:{}:{}",
                    hex(&m.entropy),
                    hex(&m.tickets_entropy),
                    join(&m.validators, |v| format!(
                        "{}{}",
                        hex(&v.bandersnatch),
                        hex(&v.ed25519)
                    ))
                ),
            };
            let tm = match &o.tickets_mark {
                None => "x".to_string(),
                Some(t) => format!("m{}", join(t, ticket_s)),
            };
            format!(
                "{}/{}/{}/{}/{}/{}/{}/{}/{}/{}/{}/{}",
                s2.tau,
                join(&s2.eta, |h| hex(h)),
                join(&s2.prev, |k| key_name(&pool, k)),
                join(&s2.active, |k| key_name(&pool, k)),
                join(&s2.pending, |k| key_name(&pool, k)),
                join(&s2.staging, |k| key_name(&pool, k)),
                join(&s2.accumulator, ticket_s),
                seal_s(&s2.seal_keys),
                hex(&s2.ring_root),
                em,
                tm,
                "ok"
            )
        }
    };
    let num = |v: &[u8]| join(v, |x| x.to_string());
    writeln!(
        w,
        "saf {e} {y} {k} {tau} {} {} {} {} {} {} {sk_s} {} {slot} {entropy} {} {} {out}",
        num(&eta),
        num(&prev),
        num(&active),
        num(&pending),
        num(&staging),
        join(&acc, |(x, a)| format!("{x}.{a}")),
        num(&root),
        join(&proofs, |(x, p0, a)| format!("{x}.{p0}.{a}")),
        join(&offs, |(b, x)| format!("{}{x}", if *b { "k" } else { "h" })),
    )
}

/// `sealv <E> <sealkeys> <eta3> <author> <slot> <unsigned hex> <seal x> <vrf x> <out>`.
fn sealv_case(w: &mut impl Write, rng: &mut Lcg) -> io::Result<()> {
    let e = 1 + (rng.next() % 6) as u32;
    let (sk, sk_s) = seal_keys_in(rng, e);
    let eta3 = (rng.next() % 256) as u8;
    let author = (rng.next() % 8) as u8;
    let slot = (rng.next() % 40) as u32;
    let unsigned: Vec<u8> = (0..rng.next() % 6)
        .map(|_| (rng.next() % 256) as u8)
        .collect();
    let sx = (rng.next() % 8) as u8;
    let vx = (rng.next() % 256) as u8;
    let params = Params {
        epoch_len: e,
        tail_start: 0,
        max_block_tickets: 0,
    };
    let b = seal_valid::<ToyVrf>(
        &params,
        &sk,
        &hash(eta3),
        &hash(author),
        slot,
        &unsigned,
        &sig(sx),
        &sig(vx),
    );
    writeln!(
        w,
        "sealv {e} {sk_s} {eta3} {author} {slot} {} {sx} {vx} {}",
        hex(&unsigned),
        if b { 1 } else { 0 }
    )
}

pub fn cases(w: &mut impl Write, rng: &mut Lcg, n: usize) -> io::Result<()> {
    for _ in 0..n / 4 {
        saf_case(w, rng)?;
    }
    for _ in 0..n / 8 {
        sealv_case(w, rng)?;
    }
    Ok(())
}
