//! Differential cases for `jam_authorization` (GP §8). Each line is checked by the `auth_*` arms of
//! `lean/DiffTest/JamAuthorization.lean`.
//!
//! Hashes are drawn from a few fixed values, so that pools, queues and guarantees share entries
//! and the removal $\ominus$ has something to remove.

use std::io::{self, Write};

use jam_authorization::{authorizations, keep_last, UsedAuth};
use jam_codec::Hash;

use crate::{hex, Lcg};

/// A list of hashes: comma-separated hex, `.` for the empty list.
fn hash_list(xs: &[Hash]) -> String {
    if xs.is_empty() {
        ".".to_string()
    } else {
        xs.iter().map(|x| hex(x)).collect::<Vec<_>>().join(",")
    }
}

/// A list of lists: `;`-separated, `-` for none.
fn lists(xs: &[Vec<Hash>]) -> String {
    if xs.is_empty() {
        "-".to_string()
    } else {
        xs.iter().map(|x| hash_list(x)).collect::<Vec<_>>().join(";")
    }
}

fn pick(rng: &mut Lcg, alphabet: &[Hash]) -> Hash {
    alphabet[(rng.next() % alphabet.len() as u64) as usize]
}

fn gen_lists(rng: &mut Lcg, alphabet: &[Hash], max_lists: u64, max_len: u64) -> Vec<Vec<Hash>> {
    let n = rng.next() % (max_lists + 1);
    (0..n)
        .map(|_| {
            let l = rng.next() % (max_len + 1);
            (0..l).map(|_| pick(rng, alphabet)).collect()
        })
        .collect()
}

/// A size near 0, near the list lengths, or near `usize::MAX`.
fn size(rng: &mut Lcg) -> usize {
    match rng.next() % 4 {
        0 => usize::MAX - (rng.next() % 3) as usize,
        _ => (rng.next() % 10) as usize,
    }
}

/// `auth <cores> <pool_size> <pools> <queues> <slot> <used> <out>`: `out` is
/// `authorizations(cores, pool_size, pools, queues, slot, used)`. `used` is `core:hash` pairs,
/// comma-separated, `-` for none.
fn auth_case(w: &mut impl Write, rng: &mut Lcg, alphabet: &[Hash]) -> io::Result<()> {
    let cores = (rng.next() % 5) as usize;
    let pool_size = size(rng);
    let pools = gen_lists(rng, alphabet, 5, 9);
    let queues = gen_lists(rng, alphabet, 5, 5);
    let slot = match rng.next() % 3 {
        0 => u32::MAX - (rng.next() % 3) as u32,
        _ => rng.next() as u32,
    };
    let used: Vec<UsedAuth> = (0..rng.next() % 6)
        .map(|_| UsedAuth {
            core: match rng.next() % 5 {
                0 => u16::MAX,
                _ => (rng.next() % 5) as u16,
            },
            authorizer: pick(rng, alphabet),
        })
        .collect();
    let out = authorizations(cores, pool_size, &pools, &queues, slot, &used);
    let used_s = if used.is_empty() {
        "-".to_string()
    } else {
        used.iter().map(|u| format!("{}:{}", u.core, hex(&u.authorizer))).collect::<Vec<_>>().join(",")
    };
    writeln!(
        w,
        "auth {cores} {pool_size} {} {} {slot} {used_s} {}",
        lists(&pools),
        lists(&queues),
        lists(&out)
    )
}

/// `auth_keep <p> <next> <n> <out>`: `out` is `keep_last(p, next, n)`; `next` is a hash or `-`.
fn keep_case(w: &mut impl Write, rng: &mut Lcg, alphabet: &[Hash]) -> io::Result<()> {
    let l = rng.next() % 10;
    let p: Vec<Hash> = (0..l).map(|_| pick(rng, alphabet)).collect();
    let next = if rng.next() % 2 == 0 { Some(pick(rng, alphabet)) } else { None };
    let n = size(rng);
    let out = keep_last(&p, next, n);
    let next_s = next.map_or("-".to_string(), |h| hex(&h));
    writeln!(w, "auth_keep {} {next_s} {n} {}", hash_list(&p), hash_list(&out))
}

/// All authorization cases; `n` is the per-function case budget of `main`.
pub fn cases(w: &mut impl Write, rng: &mut Lcg, n: usize) -> io::Result<()> {
    let alphabet: Vec<Hash> = (0..4)
        .map(|_| {
            let mut h = [0u8; 32];
            for b in h.iter_mut() {
                *b = rng.next() as u8;
            }
            h
        })
        .collect();
    for _ in 0..n / 10 {
        auth_case(w, rng, &alphabet)?;
    }
    for _ in 0..n / 20 {
        keep_case(w, rng, &alphabet)?;
    }
    Ok(())
}
