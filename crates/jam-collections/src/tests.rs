//! Tests against std's `BTreeMap`, `BTreeSet` and `sort` (test-only; the proved code uses none of them).

use super::*;
use std::collections::{BTreeMap, BTreeSet};

/// A small deterministic generator (xorshift64), so the tests need no dependencies.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    /// A hash differing from others mostly in a late octet, to exercise the lexicographic loop.
    fn hash(&mut self, spread: u64) -> [u8; 32] {
        let mut h = [7u8; 32];
        let x = self.below(spread);
        h[30] = (x >> 8) as u8;
        h[31] = x as u8;
        if self.below(4) == 0 {
            h[0] = self.below(3) as u8;
        }
        h
    }
}

fn h(b: u8) -> [u8; 32] {
    let mut x = [0u8; 32];
    x[0] = b;
    x
}

fn map_keys<K: Key, V>(m: &SortedMap<K, V>) -> Vec<K> {
    m.as_slice().iter().map(|e| e.key).collect()
}

#[test]
fn key_cmp_u32() {
    assert_eq!(1u32.key_cmp(&2), Ordering::Less);
    assert_eq!(2u32.key_cmp(&2), Ordering::Equal);
    assert_eq!(3u32.key_cmp(&2), Ordering::Greater);
    assert_eq!(0u32.key_cmp(&u32::MAX), Ordering::Less);
}

#[test]
fn key_cmp_hash_is_lexicographic() {
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    for _ in 0..2000 {
        let a = rng.hash(300);
        let b = rng.hash(300);
        assert_eq!(a.key_cmp(&b), a.cmp(&b));
    }
    // The first differing octet decides, not later ones.
    let mut a = h(1);
    let mut b = h(2);
    a[31] = 255;
    b[31] = 0;
    assert_eq!(a.key_cmp(&b), Ordering::Less);
}

#[test]
fn map_agrees_with_btreemap() {
    let mut rng = Rng(12345);
    for round in 0..50 {
        let spread = 1 + round as u64 * 3;
        let mut m: SortedMap<u32, u64> = SortedMap::empty();
        let mut r: BTreeMap<u32, u64> = BTreeMap::new();
        for step in 0..400 {
            let k = rng.below(spread) as u32;
            match rng.below(3) {
                0 | 1 => {
                    m.insert(k, step);
                    r.insert(k, step);
                }
                _ => assert_eq!(m.remove(&k), r.remove(&k).is_some()),
            }
            let q = rng.below(spread + 2) as u32;
            assert_eq!(m.get(&q), r.get(&q));
            assert_eq!(m.contains(&q), r.contains_key(&q));
            assert_eq!(m.len(), r.len());
            assert_eq!(m.is_empty(), r.is_empty());
        }
        let got: Vec<(u32, u64)> = m.as_slice().iter().map(|e| (e.key, e.value)).collect();
        let want: Vec<(u32, u64)> = r.into_iter().collect();
        assert_eq!(got, want);
    }
}

#[test]
fn map_hash_keys_agree_with_btreemap() {
    let mut rng = Rng(777);
    let mut m: SortedMap<[u8; 32], Vec<u8>> = SortedMap::empty();
    let mut r: BTreeMap<[u8; 32], Vec<u8>> = BTreeMap::new();
    for step in 0..2000u32 {
        let k = rng.hash(200);
        if rng.below(3) == 0 {
            assert_eq!(m.remove(&k), r.remove(&k).is_some());
        } else {
            m.insert(k, step.to_le_bytes().to_vec());
            r.insert(k, step.to_le_bytes().to_vec());
        }
        assert_eq!(m.get(&k), r.get(&k));
    }
    assert_eq!(map_keys(&m), r.keys().copied().collect::<Vec<_>>());
}

#[test]
fn map_remove_first_last_only() {
    let mut m: SortedMap<u32, u32> = SortedMap::from_sorted(vec![
        Entry { key: 1, value: 10 },
        Entry { key: 2, value: 20 },
        Entry { key: 3, value: 30 },
    ])
    .unwrap();
    assert!(m.remove(&1));
    assert_eq!(map_keys(&m), vec![2, 3]);
    assert!(m.remove(&3));
    assert_eq!(map_keys(&m), vec![2]);
    assert!(m.remove(&2));
    assert!(m.is_empty());
    assert!(!m.remove(&2));
}

#[test]
fn map_insert_positions() {
    let mut m: SortedMap<u32, u32> = SortedMap::empty();
    m.insert(5, 0); // into empty (push)
    m.insert(9, 0); // at the end (push)
    m.insert(1, 0); // at the front (Vec::insert)
    m.insert(7, 0); // in the middle (Vec::insert)
    m.insert(7, 1); // replace
    assert_eq!(map_keys(&m), vec![1, 5, 7, 9]);
    assert_eq!(m.get(&7), Some(&1));
}

#[test]
fn map_from_sorted_accepts_ascending() {
    assert!(SortedMap::<u32, u32>::from_sorted(vec![]).is_some());
    assert!(SortedMap::from_sorted(vec![Entry {
        key: 4u32,
        value: 0u32
    }])
    .is_some());
    assert!(SortedMap::from_sorted(vec![
        Entry {
            key: 1u32,
            value: 9u32
        },
        Entry { key: 2, value: 0 }
    ])
    .is_some());
}

/// Rejection: a repeated key (equal, not descending).
#[test]
fn map_from_sorted_rejects_duplicate() {
    assert!(SortedMap::from_sorted(vec![
        Entry {
            key: 1u32,
            value: 0u32
        },
        Entry { key: 1, value: 1 }
    ])
    .is_none());
}

/// Rejection: a descending pair (late in the sequence, after an ascending prefix).
#[test]
fn map_from_sorted_rejects_descending() {
    assert!(SortedMap::from_sorted(vec![
        Entry {
            key: 1u32,
            value: 0u32
        },
        Entry { key: 3, value: 0 },
        Entry { key: 2, value: 0 },
    ])
    .is_none());
}

#[test]
fn set_agrees_with_btreeset() {
    let mut rng = Rng(4242);
    let mut s: SortedSet<[u8; 32]> = SortedSet::empty();
    let mut r: BTreeSet<[u8; 32]> = BTreeSet::new();
    for _ in 0..3000 {
        let k = rng.hash(150);
        if rng.below(3) == 0 {
            assert_eq!(s.remove(&k), r.remove(&k));
        } else {
            s.insert(k);
            r.insert(k);
        }
        let q = rng.hash(160);
        assert_eq!(s.contains(&q), r.contains(&q));
        assert_eq!(s.len(), r.len());
    }
    assert_eq!(s.as_slice(), r.into_iter().collect::<Vec<_>>().as_slice());
}

#[test]
fn set_from_sorted() {
    assert!(SortedSet::from_sorted(vec![h(1), h(2), h(3)]).is_some());
    assert!(SortedSet::<u32>::from_sorted(vec![]).is_some());
}

/// Rejection: a repeated element.
#[test]
fn set_from_sorted_rejects_duplicate() {
    assert!(SortedSet::from_sorted(vec![h(1), h(2), h(2)]).is_none());
}

/// Rejection: a descending pair.
#[test]
fn set_from_sorted_rejects_descending() {
    assert!(SortedSet::from_sorted(vec![h(2), h(1)]).is_none());
}

#[test]
fn sort_agrees_with_std() {
    let mut rng = Rng(99);
    for n in 0..200 {
        let v: Vec<u32> = (0..n).map(|_| rng.below(n as u64 / 2 + 1) as u32).collect();
        let mut want = v.clone();
        want.sort();
        assert_eq!(merge_sort(&v), want);
        want.dedup();
        assert_eq!(sort_dedup(&v), want);
        assert_eq!(SortedSet::from_vec(&v).as_slice(), want.as_slice());
    }
}

#[test]
fn get_mut_changes_only_the_value() {
    let mut m: SortedMap<u32, u64> = SortedMap::empty();
    m.insert(3, 30);
    m.insert(1, 10);
    *m.get_mut(&3).unwrap() = 33;
    assert_eq!(m.get(&3), Some(&33));
    assert_eq!(m.get(&1), Some(&10));
    assert_eq!(map_keys(&m), vec![1, 3]);
}

/// Rejection: no value at the key.
#[test]
fn get_mut_absent_is_none() {
    let mut m: SortedMap<u32, u64> = SortedMap::empty();
    m.insert(1, 10);
    assert!(m.get_mut(&2).is_none());
    assert_eq!(map_keys(&m), vec![1]);
}

#[test]
fn clone_is_equal_and_independent() {
    let mut m: SortedMap<u32, Vec<u8>> = SortedMap::empty();
    m.insert(2, vec![2]);
    m.insert(1, vec![1]);
    let mut c = m.clone();
    assert_eq!(map_keys(&c), vec![1, 2]);
    assert_eq!(c.get(&2), Some(&vec![2]));
    c.insert(3, vec![3]);
    assert!(m.get(&3).is_none());
    let s = SortedSet::from_vec(&[5u32, 1, 3]);
    let mut t = s.clone();
    assert_eq!(t.as_slice(), &[1, 3, 5]);
    t.insert(2);
    assert_eq!(s.as_slice(), &[1, 3, 5]);
}

#[test]
fn set_is_empty() {
    assert!(SortedSet::<u32>::empty().is_empty());
    assert!(!SortedSet::from_sorted(vec![1u32]).unwrap().is_empty());
}
