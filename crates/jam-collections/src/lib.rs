//! Ordered collections for the state-transition model, written in the subset of Rust that Aeneas
//! translates. jam-lean's state holds dictionaries and sets as `Std.ExtTreeMap` and `Std.ExtTreeSet`;
//! here they are strictly key-ascending vectors with private construction ([`SortedMap`],
//! [`SortedSet`]), each operation proved to refine the corresponding `Std` operation in
//! `lean/Refines/JamCollections.lean`. [`merge_sort`] and [`sort_dedup`] implement the paper's
//! sorting and deduplication steps.
//!
//! Aeneas models neither std's `BTreeMap`/`BTreeSet` nor `slice::sort`, hence this crate.
//!
//! Performance: lookups are binary searches, O(log n). `insert` and `remove` shift elements, O(n).
//! `merge_sort` is O(n log n).
//!
//! Style: no `unsafe`, plain `while` loops, no iterator chains.

use core::cmp::Ordering;

/// A key type: a total order, given by [`Key::key_cmp`]. Keys are `Copy` (service ids, hashes), so the
/// collections copy them freely without a `Clone` call.
///
/// The refinement theorems assume `key_cmp` agrees with jam-lean's `compare` on the bridged keys
/// (`KeyRefines` in `lean/Refines/JamCollections.lean`); this is proved for each instance below.
pub trait Key: Copy {
    /// The order of `self` relative to `other`.
    fn key_cmp(&self, other: &Self) -> Ordering;
}

/// Service ids $\mathbb{N}_S$, ordered as natural numbers.
impl Key for u32 {
    fn key_cmp(&self, other: &u32) -> Ordering {
        if *self < *other {
            Ordering::Less
        } else if *self == *other {
            Ordering::Equal
        } else {
            Ordering::Greater
        }
    }
}

/// Hashes $\mathbb{H}$ (and other 32-octet keys), ordered lexicographically, as jam-lean orders
/// octet sequences.
impl Key for [u8; 32] {
    fn key_cmp(&self, other: &[u8; 32]) -> Ordering {
        let mut i = 0;
        while i < 32 {
            if self[i] != other[i] {
                if self[i] < other[i] {
                    return Ordering::Less;
                } else {
                    return Ordering::Greater;
                }
            }
            i += 1;
        }
        Ordering::Equal
    }
}

/// Whether `a` is strictly below `b`.
fn key_lt<K: Key>(a: &K, b: &K) -> bool {
    match a.key_cmp(b) {
        Ordering::Less => true,
        _ => false,
    }
}

// ---------------------------------------------------------------------------------------------
// SortedMap
// ---------------------------------------------------------------------------------------------

/// One entry $k \mapsto v$ of a [`SortedMap`].
pub struct Entry<K, V> {
    pub key: K,
    pub value: V,
}

/// Cloning an entry copies its key and clones its value. (Needed only for the placeholder in
/// [`SortedMap::remove`].)
impl<K: Key, V: Clone> Clone for Entry<K, V> {
    fn clone(&self) -> Entry<K, V> {
        Entry {
            key: self.key,
            value: self.value.clone(),
        }
    }
}

/// A dictionary $K \to V$, held as entries in strictly ascending key order. The field is private:
/// a map is built only by [`SortedMap::empty`] or [`SortedMap::from_sorted`] (which checks the
/// order), and changed only by operations that keep the order.
pub struct SortedMap<K, V>(Vec<Entry<K, V>>);

/// Whether the entries' keys are strictly ascending.
fn entries_strictly_ascending<K: Key, V>(v: &[Entry<K, V>]) -> bool {
    let mut i = 1;
    while i < v.len() {
        if !key_lt(&v[i - 1].key, &v[i].key) {
            return false;
        }
        i += 1;
    }
    true
}

impl<K: Key, V> SortedMap<K, V> {
    /// The empty dictionary.
    pub fn empty() -> SortedMap<K, V> {
        SortedMap(Vec::new())
    }

    /// The dictionary of the given entries, if their keys are strictly ascending.
    pub fn from_sorted(v: Vec<Entry<K, V>>) -> Option<SortedMap<K, V>> {
        if entries_strictly_ascending(&v) {
            Some(SortedMap(v))
        } else {
            None
        }
    }

    /// Binary search: `(true, i)` if entry `i` has key `k`, else `(false, i)` with `i` the position
    /// at which `k` would be inserted.
    fn find(&self, k: &K) -> (bool, usize) {
        let mut lo = 0;
        let mut hi = self.0.len();
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            match self.0[mid].key.key_cmp(k) {
                Ordering::Less => lo = mid + 1,
                Ordering::Equal => return (true, mid),
                Ordering::Greater => hi = mid,
            }
        }
        (false, lo)
    }

    /// The value at `k`, if any.
    pub fn get(&self, k: &K) -> Option<&V> {
        let (found, i) = self.find(k);
        if found {
            Some(&self.0[i].value)
        } else {
            None
        }
    }

    /// Whether `k` has a value.
    pub fn contains(&self, k: &K) -> bool {
        let (found, _) = self.find(k);
        found
    }

    /// The value at `k`, mutably, if any. Changing the value keeps the keys, so the order holds.
    pub fn get_mut(&mut self, k: &K) -> Option<&mut V> {
        let (found, i) = self.find(k);
        if found {
            Some(&mut self.0[i].value)
        } else {
            None
        }
    }

    /// Sets `k` to `v`, replacing any value it had.
    pub fn insert(&mut self, k: K, v: V) {
        let (found, i) = self.find(&k);
        if found {
            self.0[i].value = v;
        } else if i == self.0.len() {
            self.0.push(Entry { key: k, value: v });
        } else {
            self.0.insert(i, Entry { key: k, value: v });
        }
    }

    /// The number of entries.
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Whether there are no entries.
    pub fn is_empty(&self) -> bool {
        self.0.len() == 0
    }

    /// The entries, in ascending key order.
    pub fn as_slice(&self) -> &[Entry<K, V>] {
        &self.0
    }
}

impl<K: Key, V: Clone> SortedMap<K, V> {
    /// Removes `k`'s entry; returns whether there was one.
    ///
    /// Aeneas models no shrinking `Vec` operation but `resize`, which takes a placeholder element
    /// and drops it when shrinking. So the entry is moved to the end by adjacent swaps (keeping the
    /// others' order), and `resize` cuts it off; the placeholder is a clone of an entry, whose
    /// value is never used.
    pub fn remove(&mut self, k: &K) -> bool {
        let (found, i) = self.find(k);
        if !found {
            return false;
        }
        let n = self.0.len();
        let mut j = i;
        while j + 1 < n {
            self.0.swap(j, j + 1);
            j += 1;
        }
        let placeholder = self.0[0].clone();
        self.0.resize(n - 1, placeholder);
        true
    }
}

// ---------------------------------------------------------------------------------------------
// SortedSet
// ---------------------------------------------------------------------------------------------

/// Cloning a dictionary clones its entries, in order.
impl<K: Key, V: Clone> Clone for SortedMap<K, V> {
    fn clone(&self) -> SortedMap<K, V> {
        SortedMap(self.0.clone())
    }
}

/// A set of keys, held in strictly ascending order. The field is private: a set is built only by
/// [`SortedSet::empty`], [`SortedSet::from_sorted`] (which checks the order) or
/// [`SortedSet::from_vec`] (which sorts and deduplicates).
pub struct SortedSet<K>(Vec<K>);

/// Whether the keys are strictly ascending.
fn strictly_ascending<K: Key>(v: &[K]) -> bool {
    let mut i = 1;
    while i < v.len() {
        if !key_lt(&v[i - 1], &v[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// Cloning a set copies its keys, in order.
impl<K: Key> Clone for SortedSet<K> {
    fn clone(&self) -> SortedSet<K> {
        SortedSet(self.0.clone())
    }
}

impl<K: Key> SortedSet<K> {
    /// The empty set.
    pub fn empty() -> SortedSet<K> {
        SortedSet(Vec::new())
    }

    /// The set of the given keys, if they are strictly ascending.
    pub fn from_sorted(v: Vec<K>) -> Option<SortedSet<K>> {
        if strictly_ascending(&v) {
            Some(SortedSet(v))
        } else {
            None
        }
    }

    /// The set of the given keys, in any order and with any repetition.
    pub fn from_vec(v: &[K]) -> SortedSet<K> {
        SortedSet(sort_dedup(v))
    }

    /// Binary search, as [`SortedMap::find`].
    fn find(&self, k: &K) -> (bool, usize) {
        let mut lo = 0;
        let mut hi = self.0.len();
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            match self.0[mid].key_cmp(k) {
                Ordering::Less => lo = mid + 1,
                Ordering::Equal => return (true, mid),
                Ordering::Greater => hi = mid,
            }
        }
        (false, lo)
    }

    /// Whether `k` is in the set.
    pub fn contains(&self, k: &K) -> bool {
        let (found, _) = self.find(k);
        found
    }

    /// Adds `k`.
    pub fn insert(&mut self, k: K) {
        let (found, i) = self.find(&k);
        if found {
        } else if i == self.0.len() {
            self.0.push(k);
        } else {
            self.0.insert(i, k);
        }
    }

    /// Removes `k`; returns whether it was present. As [`SortedMap::remove`], with a copied key as
    /// the placeholder.
    pub fn remove(&mut self, k: &K) -> bool {
        let (found, i) = self.find(k);
        if !found {
            return false;
        }
        let n = self.0.len();
        let mut j = i;
        while j + 1 < n {
            self.0.swap(j, j + 1);
            j += 1;
        }
        let placeholder = self.0[0];
        self.0.resize(n - 1, placeholder);
        true
    }

    /// The number of elements.
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Whether the set is empty.
    pub fn is_empty(&self) -> bool {
        self.0.len() == 0
    }

    /// The elements, in ascending order.
    pub fn as_slice(&self) -> &[K] {
        &self.0
    }
}

// ---------------------------------------------------------------------------------------------
// Sorting
// ---------------------------------------------------------------------------------------------

/// Merges two ascending sequences into one ascending sequence holding both.
fn merge<K: Key>(a: &[K], b: &[K]) -> Vec<K> {
    let mut out = Vec::new();
    let mut i = 0;
    let mut j = 0;
    while i < a.len() && j < b.len() {
        if key_lt(&b[j], &a[i]) {
            out.push(b[j]);
            j += 1;
        } else {
            out.push(a[i]);
            i += 1;
        }
    }
    while i < a.len() {
        out.push(a[i]);
        i += 1;
    }
    while j < b.len() {
        out.push(b[j]);
        j += 1;
    }
    out
}

/// `v[lo..hi]`, sorted ascending (top-down merge sort).
fn merge_sort_range<K: Key>(v: &[K], lo: usize, hi: usize) -> Vec<K> {
    if hi - lo <= 1 {
        let mut out = Vec::new();
        if lo < hi {
            out.push(v[lo]);
        }
        out
    } else {
        let mid = lo + (hi - lo) / 2;
        let a = merge_sort_range(v, lo, mid);
        let b = merge_sort_range(v, mid, hi);
        merge(&a, &b)
    }
}

/// `v` sorted ascending. Refines `List.mergeSort` on the bridged keys.
pub fn merge_sort<K: Key>(v: &[K]) -> Vec<K> {
    merge_sort_range(v, 0, v.len())
}

/// `v` sorted strictly ascending, without repetitions. Refines `(l.eraseDups).mergeSort` on the
/// bridged keys (GP's ordered set of a sequence, as in jam-lean's `Accumulation`).
pub fn sort_dedup<K: Key>(v: &[K]) -> Vec<K> {
    let s = merge_sort(v);
    let mut out: Vec<K> = Vec::new();
    let mut i = 0;
    while i < s.len() {
        if out.len() == 0 || key_lt(&out[out.len() - 1], &s[i]) {
            out.push(s[i]);
        }
        i += 1;
    }
    out
}

#[cfg(test)]
mod tests;

// The proofs assume a 64-bit `usize` (hypothesis `h64 : 2 ^ 32 < Usize.max` in every theorem that
// needs it; README "Preconditions"). Lean cannot discharge it: Aeneas's `Usize` width is Lean's
// opaque `System.Platform.numBits`. This makes the compiler refuse any other target, so `h64` holds
// of every build of this crate and of every crate depending on it. (At the end of the file so that
// it does not shift the source line numbers recorded in `lean/Generated`.)
#[cfg(not(target_pointer_width = "64"))]
compile_error!("jam-rs-verified's proofs assume a 64-bit target (hypothesis h64); refusing to build");
