//! Differential cases for `jam_preimages` (GP §12.4). Each line is checked by the `pre` arm of
//! `lean/DiffTest/JamPreimages.lean`.
//!
//! The prior and post-accumulation accounts are built from request lists (`request_set` on empty
//! accounts), as jam-account's difftest builds accounts, and the extrinsic draws mostly requested
//! pairs, so every check and both integration branches occur.

use std::io::{self, Write};

use jam_account::{Accounts, Hasher, ServiceAccount};
use jam_codec::Preimage;
use jam_collections::SortedMap;
use jam_preimages::{preimages, PreimageError};

use crate::{hex, Lcg};

struct Blake2b256;
impl Hasher for Blake2b256 {
    fn hash256(m: &[u8]) -> [u8; 32] {
        use blake2::Digest;
        blake2::Blake2b::<blake2::digest::consts::U32>::digest(m).into()
    }
}
type B = Blake2b256;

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

/// A request: service, data, history.
type Req = (u32, Vec<u8>, Vec<u32>);

fn build(reqs: &[Req]) -> Accounts {
    let mut d: Accounts = SortedMap::empty();
    for (s, data, t) in reqs {
        if !d.contains(s) {
            d.insert(*s, empty_account());
        }
        let _ = d.get_mut(s).unwrap().request_set::<B>(&B::hash256(data), data.len() as u32, t);
    }
    d
}

fn reqs_s(reqs: &[Req]) -> String {
    if reqs.is_empty() {
        return "-".to_string();
    }
    reqs.iter()
        .map(|(s, d, t)| {
            let ts = if t.is_empty() { "-".to_string() } else { t.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(":") };
            format!("{s}.{}.{ts}", hex(d))
        })
        .collect::<Vec<_>>()
        .join(",")
}

fn err_index(e: &PreimageError) -> u8 {
    match e {
        PreimageError::NotSortedUnique => 0,
        PreimageError::Unneeded => 1,
        PreimageError::TooMany => 2,
        PreimageError::TooMuchData => 3,
    }
}

/// `pre <slot> <prior requests> <post requests> <xs> <out>`: requests `s.data.hist` (hist
/// `:`-separated, `-` empty); xs `s.data`; out `e<n>` or `o` and, per pair of xs, the request history
/// (`x` or `s<slots>`) and whether the preimage is held (`p0`/`p1`) in the result.
fn case(w: &mut impl Write, rng: &mut Lcg) -> io::Result<()> {
    let blobs: Vec<Vec<u8>> = (0..4).map(|i| (0..i).map(|_| rng.next() as u8).collect()).collect();
    let svc = |rng: &mut Lcg| (rng.next() % 3) as u32;
    let mut prior: Vec<Req> = Vec::new();
    for _ in 0..rng.next() % 5 {
        let t = if rng.next() % 4 == 0 { vec![(rng.next() % 9) as u32] } else { vec![] };
        prior.push((svc(rng), blobs[(rng.next() % 4) as usize].clone(), t));
    }
    let mut post = prior.clone();
    for _ in 0..rng.next() % 3 {
        let t = if rng.next() % 2 == 0 { vec![(rng.next() % 9) as u32] } else { vec![] };
        post.push((svc(rng), blobs[(rng.next() % 4) as usize].clone(), t));
    }
    let mut xs: Vec<Preimage> = (0..rng.next() % 4)
        .map(|_| {
            if !prior.is_empty() && rng.next() % 3 != 0 {
                let r = &prior[(rng.next() % prior.len() as u64) as usize];
                Preimage { requester: r.0, blob: r.1.clone() }
            } else {
                Preimage { requester: svc(rng), blob: blobs[(rng.next() % 4) as usize].clone() }
            }
        })
        .collect();
    if rng.next() % 4 != 0 {
        xs.sort_by(|a, b| (a.requester, &a.blob).cmp(&(b.requester, &b.blob)));
        xs.dedup_by(|a, b| a.requester == b.requester && a.blob == b.blob);
    }
    if rng.next() % 40 == 0 {
        while xs.len() <= 256 {
            xs.push(Preimage { requester: 0, blob: vec![] });
        }
    }
    let slot = (rng.next() % 20) as u32;
    let line = format!(
        "pre {slot} {} {} {}",
        reqs_s(&prior),
        reqs_s(&post),
        if xs.is_empty() { "-".to_string() } else { xs.iter().map(|p| format!("{}.{}", p.requester, hex(&p.blob))).collect::<Vec<_>>().join(",") }
    );
    let out = match preimages::<B>(&build(&prior), build(&post), &xs, slot) {
        Err(e) => format!("e{}", err_index(&e)),
        Ok(d) => {
            let parts: Vec<String> = xs
                .iter()
                .map(|p| {
                    let h = B::hash256(&p.blob);
                    match d.get(&p.requester) {
                        None => "n".to_string(),
                        Some(a) => {
                            let q = match a.request_get::<B>(&h, p.blob.len() as u64) {
                                None => "x".to_string(),
                                Some(t) => format!(
                                    "s{}",
                                    if t.is_empty() { "-".to_string() } else { t.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(":") }
                                ),
                            };
                            format!("{q}p{}", a.preimages.contains(&h) as u8)
                        }
                    }
                })
                .collect();
            format!("o{}", parts.join(","))
        }
    };
    writeln!(w, "{line} {out}")
}

pub fn cases(w: &mut impl Write, rng: &mut Lcg, n: usize) -> io::Result<()> {
    for _ in 0..n / 20 {
        case(w, rng)?;
    }
    Ok(())
}
