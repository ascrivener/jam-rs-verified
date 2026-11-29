//! Differential cases for `jam_account`. Each line is checked by the `acct_*` arms of
//! `lean/DiffTest/JamAccount.lean`.
//!
//! Accounts are built by a sequence of operations from an empty account (their dictionaries are
//! `SortedMap`s, whose field is private), so an `acct_ops` case is the operation sequence, each
//! operation's result and the final footprint.

use std::io::{self, Write};

use jam_account::{
    available_at, decode_slots, effective_supervisor, encode_slots, request_footprint, request_key,
    storage_key, threshold, write_footprint, Accounts, Hasher, ServiceAccount,
};
use jam_collections::SortedMap;

use crate::{hex, Lcg};

/// Blake2b-256 from the `blake2` crate, as the hash parameter. The Lean side uses jam-lean's own
/// `JAM.Blake2b.hash256`.
struct Blake2b256;
impl Hasher for Blake2b256 {
    fn hash256(m: &[u8]) -> [u8; 32] {
        use blake2::Digest;
        blake2::Blake2b::<blake2::digest::consts::U32>::digest(m).into()
    }
}
type B = Blake2b256;

fn nums(xs: &[u32]) -> String {
    if xs.is_empty() {
        "-".to_string()
    } else {
        xs.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",")
    }
}

fn opt_slots(o: &Option<Vec<u32>>) -> String {
    match o {
        None => "x".to_string(),
        Some(t) => format!(
            "s{}",
            if t.is_empty() { "-".to_string() } else { t.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(":") }
        ),
    }
}

fn opt_pair(o: Option<(u32, u64)>) -> String {
    match o {
        None => "x".to_string(),
        Some((i, o)) => format!("{i}.{o}"),
    }
}

fn empty_account() -> ServiceAccount {
    ServiceAccount {
        entries: SortedMap::empty(),
        preimages: SortedMap::empty(),
        items: 0,
        octets: 0,
        gratis: 0,
        code_hash: [0; 32],
        balance: 0,
        supervisor: 0,
        supervisor_created: 0,
        supervisor_balance: 0,
        min_acc_gas: 0,
        min_memo_gas: 0,
        created: 0,
        last_acc: 0,
        parent: 0,
    }
}

fn bytes(rng: &mut Lcg, len: usize) -> Vec<u8> {
    (0..len).map(|_| rng.next() as u8).collect()
}

/// A request history: 0–3 small timeslots.
fn slots(rng: &mut Lcg) -> Vec<u32> {
    let n = (rng.next() % 4) as usize;
    (0..n).map(|_| (rng.next() % 12) as u32).collect()
}

/// `acct_ops <items0>.<octets0> <ops> <results> <items>.<octets>`, from an empty account with the
/// initial footprint `items0`, `octets0`. Ops, `,`-separated, arguments `.`-separated in hex
/// or decimal: `wK.V` storage write, `gK` storage get, `pP` add preimage P (keyed by its hash),
/// `sH.Z.T` request set (T `:`-separated, `-` empty), `qH.Z` request get, `eH.Z` request erase,
/// `lH.T` historical lookup. Results, one per op: `0|1` for w and s, the value hex or `n` for g and
/// l, `x` or `s<slots>` (`:`-separated, `-` empty) for q and `acct_decode_slots`, `-` for p and e.
fn ops_case(w: &mut impl Write, rng: &mut Lcg, len: usize) -> io::Result<()> {
    let mut a = empty_account();
    if rng.next() % 4 == 0 {
        // near the footprint bounds, so the "does not fit" paths occur
        a.items = u32::MAX - (rng.next() % 3) as u32;
    }
    if rng.next() % 4 == 0 {
        a.octets = u64::MAX - (rng.next() % 200);
    }
    let init = format!("{}.{}", a.items, a.octets);
    let blobs: Vec<Vec<u8>> = (0..3).map(|i| bytes(rng, 1 + i)).collect();
    let hashes: Vec<[u8; 32]> = blobs.iter().map(|b| B::hash256(b)).collect();
    let (mut ops, mut res) = (Vec::new(), Vec::new());
    for _ in 0..len {
        let kl = (rng.next() % 3) as usize;
        let k: Vec<u8> = (0..kl).map(|_| (rng.next() % 2) as u8).collect();
        let hi = (rng.next() % 3) as usize;
        let h = hashes[hi];
        let z = if rng.next() % 2 == 0 { blobs[hi].len() as u32 } else { (rng.next() % 4) as u32 };
        match rng.next() % 7 {
            0 => {
                let vl = (rng.next() % 3) as usize;
                let v = bytes(rng, vl);
                ops.push(format!("w{}.{}", hex(&k), hex(&v)));
                res.push((a.storage_write::<B>(&k, &v) as u8).to_string());
            }
            1 => {
                ops.push(format!("g{}", hex(&k)));
                res.push(a.storage_get::<B>(&k).map_or("n".to_string(), |v| hex(v)));
            }
            2 => {
                ops.push(format!("p{}", hex(&blobs[hi])));
                a.preimages.insert(h, blobs[hi].clone());
                res.push("-".to_string());
            }
            3 => {
                let t = slots(rng);
                let ts = if t.is_empty() {
                    "-".to_string()
                } else {
                    t.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(":")
                };
                ops.push(format!("s{}.{z}.{ts}", hex(&h)));
                res.push((a.request_set::<B>(&h, z, &t) as u8).to_string());
            }
            4 => {
                let zq = if rng.next() % 8 == 0 { rng.next() } else { z as u64 };
                ops.push(format!("q{}.{zq}", hex(&h)));
                res.push(opt_slots(&a.request_get::<B>(&h, zq)));
            }
            5 => {
                ops.push(format!("e{}.{z}", hex(&h)));
                a.request_erase::<B>(&h, z);
                res.push("-".to_string());
            }
            _ => {
                let t = (rng.next() % 12) as u32;
                ops.push(format!("l{}.{t}", hex(&h)));
                res.push(a.historical_lookup::<B>(t, &h).map_or("n".to_string(), |v| hex(v)));
            }
        }
    }
    writeln!(w, "acct_ops {init} {} {} {}.{}", ops.join(","), res.join(","), a.items, a.octets)
}

/// `acct_supervisor <accounts> <s> <result>`; accounts `id.supervisor.supcreated.created`, `,`-joined.
fn supervisor_case(w: &mut impl Write, rng: &mut Lcg) -> io::Result<()> {
    let mut d: Accounts = SortedMap::empty();
    let mut desc = Vec::new();
    for _ in 0..(rng.next() % 5) {
        let id = (rng.next() % 6) as u32;
        let mut a = empty_account();
        a.supervisor = (rng.next() % 6) as u32;
        a.supervisor_created = (rng.next() % 3) as u32;
        a.created = (rng.next() % 3) as u32;
        desc.push(format!("{id}.{}.{}.{}", a.supervisor, a.supervisor_created, a.created));
        d.insert(id, a);
    }
    let s = (rng.next() % 7) as u32;
    let desc = if desc.is_empty() { "-".to_string() } else { desc.join(",") };
    writeln!(w, "acct_supervisor {desc} {s} {}", effective_supervisor(&d, s))
}

pub fn cases(w: &mut impl Write, rng: &mut Lcg, n: usize) -> io::Result<()> {
    // decode_slots: valid encodings, near misses and random octets
    for t in [vec![], vec![0u32], vec![1, u32::MAX], vec![7, 8, 9], vec![1, 2, 3, 4]] {
        let e = encode_slots(&t);
        writeln!(w, "acct_encode_slots {} {}", nums(&t), hex(&e))?;
        writeln!(w, "acct_decode_slots {} {}", hex(&e), opt_slots(&decode_slots(&e)))?;
    }
    for _ in 0..n / 4 {
        let len = (rng.next() % 15) as usize;
        let mut v = bytes(rng, len);
        if !v.is_empty() && rng.next() % 2 == 0 {
            v[0] = (rng.next() % 5) as u8;
        }
        writeln!(w, "acct_decode_slots {} {}", hex(&v), opt_slots(&decode_slots(&v)))?;
        let t = slots(rng);
        writeln!(w, "acct_encode_slots {} {}", nums(&t), hex(&encode_slots(&t)))?;
    }
    // footprints and the threshold, with values near the bounds
    let edge = |rng: &mut Lcg, max: u64| -> u64 {
        match rng.next() % 3 {
            0 => max - rng.next() % 100,
            1 => rng.next() % 100,
            _ => rng.spread() & max,
        }
    };
    for _ in 0..n / 2 {
        let items = edge(rng, u32::MAX as u64) as u32;
        let octets = edge(rng, u64::MAX);
        let klen = edge(rng, u64::MAX);
        let vlen = if rng.next() % 3 == 0 { 0 } else { edge(rng, u64::MAX) };
        let old = if rng.next() % 2 == 0 { None } else { Some(edge(rng, u64::MAX)) };
        let olds = old.map_or("-".to_string(), |l| l.to_string());
        writeln!(
            w,
            "acct_write_fp {items} {octets} {klen} {olds} {vlen} {}",
            opt_pair(write_footprint(items, octets, klen, old, vlen))
        )?;
        let ex = rng.next() % 2 == 0;
        let z = edge(rng, u32::MAX as u64) as u32;
        writeln!(
            w,
            "acct_req_fp {items} {octets} {} {z} {}",
            ex as u8,
            opt_pair(request_footprint(items, octets, ex, z))
        )?;
        let gratis = edge(rng, u64::MAX);
        writeln!(w, "acct_threshold {items} {octets} {gratis} {}", threshold(items, octets, gratis))?;
    }
    for _ in 0..n / 4 {
        let n = (rng.next() % 5) as usize;
        let l: Vec<u32> = (0..n).map(|_| (rng.next() % 8) as u32).collect();
        let t = (rng.next() % 8) as u32;
        writeln!(w, "acct_available {} {t} {}", nums(&l), available_at(&l, t) as u8)?;
    }
    for _ in 0..n / 8 {
        let kl = (rng.next() % 40) as usize;
        let k = bytes(rng, kl);
        writeln!(w, "acct_storage_key {} {}", hex(&k), hex(&storage_key::<B>(&k).0))?;
        let mut h = [0u8; 32];
        h.copy_from_slice(&bytes(rng, 32));
        let z = rng.next() as u32;
        writeln!(w, "acct_request_key {} {z} {}", hex(&h), hex(&request_key::<B>(&h, z).0))?;
    }
    for _ in 0..n / 4 {
        let len = 1 + (rng.next() % 12) as usize;
        ops_case(w, rng, len)?;
        supervisor_case(w, rng)?;
    }
    Ok(())
}
