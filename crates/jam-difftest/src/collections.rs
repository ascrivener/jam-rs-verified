//! Differential cases for `jam_collections`. Each line is checked by the `coll_*` arms of
//! `lean/DiffTest/JamCollections.lean`.
//!
//! Maps and sets are built by a sequence of operations from `empty` (their field is private), so
//! each case is the operation sequence plus what the Rust returned: every operation's result and the
//! final contents.

use std::io::{self, Write};

use jam_collections::{merge_sort, sort_dedup, Entry, SortedMap, SortedSet};

use crate::{hex, Lcg};

fn nums(xs: &[u32]) -> String {
    if xs.is_empty() {
        "-".to_string()
    } else {
        xs.iter()
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join(",")
    }
}

fn hashes(xs: &[[u8; 32]]) -> String {
    if xs.is_empty() {
        "-".to_string()
    } else {
        xs.iter().map(|x| hex(x)).collect::<Vec<_>>().join(",")
    }
}

/// `coll_map <ops> <results> <entries>` on a `SortedMap<u32, u32>`. Ops: `iK.V` (insert), `rK`
/// (remove), `gK` (get), `cK` (contains). Results, one per op: `-` for insert, `0|1` for remove and
/// contains, the value or `n` for get. Entries: `K.V` in order.
fn map_case(w: &mut impl Write, rng: &mut Lcg, len: usize, spread: u64) -> io::Result<()> {
    let mut m: SortedMap<u32, u32> = SortedMap::empty();
    let (mut ops, mut res) = (Vec::new(), Vec::new());
    for _ in 0..len {
        let k = (rng.next() % spread) as u32;
        match rng.next() % 5 {
            0 | 1 => {
                let v = rng.next() as u32;
                m.insert(k, v);
                ops.push(format!("i{k}.{v}"));
                res.push("-".to_string());
            }
            2 => {
                ops.push(format!("r{k}"));
                res.push((m.remove(&k) as u8).to_string());
            }
            3 => {
                ops.push(format!("g{k}"));
                res.push(m.get(&k).map_or("n".to_string(), |v| v.to_string()));
            }
            _ => {
                ops.push(format!("c{k}"));
                res.push((m.contains(&k) as u8).to_string());
            }
        }
    }
    let es: Vec<String> = m
        .as_slice()
        .iter()
        .map(|e| format!("{}.{}", e.key, e.value))
        .collect();
    let j = |v: Vec<String>| {
        if v.is_empty() {
            "-".to_string()
        } else {
            v.join(",")
        }
    };
    writeln!(w, "coll_map {} {} {} {}", j(ops), j(res), j(es), m.len())
}

/// `coll_set <ops> <results> <elements>` on a `SortedSet<[u8; 32]>`. Ops: `iH`, `rH`, `cH` with `H`
/// a hash in hex; results `-` for insert, `0|1` otherwise.
fn set_case(w: &mut impl Write, rng: &mut Lcg, len: usize, spread: u64) -> io::Result<()> {
    let mut s: SortedSet<[u8; 32]> = SortedSet::empty();
    let (mut ops, mut res) = (Vec::new(), Vec::new());
    for _ in 0..len {
        // Keys equal but for a late octet, sometimes differing early: exercises the octet loop.
        let mut h = [0x5au8; 32];
        h[31] = (rng.next() % spread) as u8;
        if rng.next() % 4 == 0 {
            h[0] = (rng.next() % 3) as u8;
        }
        match rng.next() % 3 {
            0 => {
                s.insert(h);
                ops.push(format!("i{}", hex(&h)));
                res.push("-".to_string());
            }
            1 => {
                ops.push(format!("r{}", hex(&h)));
                res.push((s.remove(&h) as u8).to_string());
            }
            _ => {
                ops.push(format!("c{}", hex(&h)));
                res.push((s.contains(&h) as u8).to_string());
            }
        }
    }
    let j = |v: Vec<String>| {
        if v.is_empty() {
            "-".to_string()
        } else {
            v.join(",")
        }
    };
    writeln!(w, "coll_set {} {} {}", j(ops), j(res), hashes(s.as_slice()))
}

/// `coll_sort <xs> <sorted> <sorted-dedup>`.
fn sort_case(w: &mut impl Write, xs: &[u32]) -> io::Result<()> {
    writeln!(
        w,
        "coll_sort {} {} {}",
        nums(xs),
        nums(&merge_sort(xs)),
        nums(&sort_dedup(xs))
    )
}

/// `coll_map_from_sorted <keys> <0|1>` (values = keys) and `coll_set_from_sorted <hashes> <0|1>`.
fn from_sorted_cases(w: &mut impl Write, ks: &[u32]) -> io::Result<()> {
    let es: Vec<Entry<u32, u32>> = ks.iter().map(|&k| Entry { key: k, value: k }).collect();
    let ok = SortedMap::from_sorted(es).is_some();
    writeln!(w, "coll_map_from_sorted {} {}", nums(ks), ok as u8)?;
    let hs: Vec<[u8; 32]> = ks
        .iter()
        .map(|&k| {
            let mut h = [0u8; 32];
            h[28..].copy_from_slice(&k.to_be_bytes());
            h
        })
        .collect();
    let ok = SortedSet::from_sorted(hs.clone()).is_some();
    writeln!(w, "coll_set_from_sorted {} {}", hashes(&hs), ok as u8)
}

/// The collection cases: fixed rejection paths of `from_sorted` (each alone: a duplicate, a
/// descending pair), then `n / 50` random operation sequences, sorts and order checks.
pub fn cases(w: &mut impl Write, rng: &mut Lcg, n: usize) -> io::Result<()> {
    from_sorted_cases(w, &[])?;
    from_sorted_cases(w, &[7])?;
    from_sorted_cases(w, &[1, 2, 3])?;
    from_sorted_cases(w, &[1, 2, 2])?; // duplicate only
    from_sorted_cases(w, &[1, 3, 2])?; // descending only
    from_sorted_cases(w, &[0, u32::MAX])?;
    sort_case(w, &[])?;
    sort_case(w, &[u32::MAX, 0, u32::MAX])?;
    for c in 0..n / 50 {
        let len = c % 40;
        let spread = 1 + (c as u64 % 30);
        map_case(w, rng, len, spread)?;
        set_case(w, rng, len, spread)?;
        let xs: Vec<u32> = (0..len)
            .map(|_| (rng.next() % (spread * 3)) as u32)
            .collect();
        sort_case(w, &xs)?;
        let mut ys = xs.clone();
        if c % 2 == 0 {
            ys.sort();
        }
        if c % 4 == 0 {
            ys.dedup();
        }
        from_sorted_cases(w, &ys)?;
    }
    Ok(())
}
