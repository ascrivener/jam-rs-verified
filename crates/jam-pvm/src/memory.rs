//! The PVM memory $\mu$ (GP §4.7 eq. `pvmmemory`, §A.4; jam-lean's `PVM.Memory`), the loads and stores
//! of §A.5, and the memory-access exception $\varepsilon^\mu$ (GP eq. (A.9), jam-lean's `PVM.memoryException`).
//! Proved in `lean/Refines/JamPvm/Memory.lean`.
//!
//! The representation mirrors jam-lean's `Memory` exactly: octets by address and access modes by
//! page index, each a map with strictly ascending keys ([`SortedMap`]). As in jam-lean, an absent
//! address reads 0 and `write` stores whatever it writes, explicit zeros included, so the bridge to
//! jam-lean is a plain field-by-field translation and the theorems are exact equalities.

/// $\mathsf{Z}_P = 2^{12}$, the page size (GP eq. `pvmmemory`).
pub const PAGE_SIZE: u32 = 4096;

/// A map from `u32` keys, held as entries in strictly ascending key order. The field is private:
/// every operation keeps the order (each is proved to, in `Refines/JamPvm/Memory.lean`).
pub struct SortedMap<V> {
    entries: Vec<(u32, V)>,
}

impl<V: Copy> SortedMap<V> {
    /// The empty map.
    pub fn new() -> SortedMap<V> {
        SortedMap { entries: Vec::new() }
    }

    /// The number of entries.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// The position of the first entry whose key is at least `k` (the entry count if none).
    fn lower_bound(&self, k: u32) -> usize {
        let mut lo: usize = 0;
        let mut hi: usize = self.entries.len();
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if self.entries[mid].0 < k {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        lo
    }

    /// The value at `k`, if any.
    pub fn get(&self, k: u32) -> Option<V> {
        let i = self.lower_bound(k);
        if i < self.entries.len() && self.entries[i].0 == k {
            Some(self.entries[i].1)
        } else {
            None
        }
    }

    /// Sets the value at `k` to `v`, replacing any value there.
    pub fn insert(&mut self, k: u32, v: V) {
        let i = self.lower_bound(k);
        if i < self.entries.len() {
            if self.entries[i].0 == k {
                self.entries[i].1 = v;
            } else {
                self.entries.insert(i, (k, v));
            }
        } else {
            // At the end. (Aeneas's model of `Vec::insert` requires `i < len`, stricter than Rust's
            // `i <= len`, so the end case uses `push`.)
            self.entries.push((k, v));
        }
    }
}

/// A page's access mode: $R$ (read-only) or $W$ (read-write). An inaccessible page ($\emptyset$) is
/// absent from the page map.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Access {
    Read,
    Write,
}

/// PVM RAM $\mu$: octets by address (absent addresses hold 0) and access modes by page index
/// (absent pages are inaccessible).
pub struct Memory {
    bytes: SortedMap<u8>,
    pages: SortedMap<Access>,
}

/// $\varepsilon^\mu$ (GP eq. (A.9)): no exception, a panic (☇), or a page fault at the given address.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum MemCheck {
    Ok,
    Panic,
    Fault(u64),
}

impl Memory {
    /// The empty RAM: every octet 0, every page inaccessible.
    ///
    /// Refines `PVM.Memory.empty`.
    pub fn empty() -> Memory {
        Memory { bytes: SortedMap::new(), pages: SortedMap::new() }
    }

    /// $\mu^\circlearrowleft_a$, the octet at `a`.
    ///
    /// Refines `PVM.Memory.read`.
    pub fn read(&self, a: u32) -> u8 {
        match self.bytes.get(a) {
            Some(v) => v,
            None => 0,
        }
    }

    /// $\mu'^\circlearrowleft_a = v$.
    ///
    /// Refines `PVM.Memory.write`.
    pub fn write(&mut self, a: u32, v: u8) {
        self.bytes.insert(a, v)
    }

    /// $a \in \mathbb{V}_\mu$: the page of `a` is accessible.
    ///
    /// Refines `PVM.Memory.readable`.
    pub fn readable(&self, a: u32) -> bool {
        match self.pages.get(a / PAGE_SIZE) {
            Some(_) => true,
            None => false,
        }
    }

    /// $a \in \mathbb{V}^\ast_\mu$: the page of `a` is writable.
    ///
    /// Refines `PVM.Memory.writable`.
    pub fn writable(&self, a: u32) -> bool {
        match self.pages.get(a / PAGE_SIZE) {
            Some(Access::Write) => true,
            _ => false,
        }
    }

    /// Sets the access mode of page `p` (a page index, below $2^{20}$ for the pages of RAM).
    pub fn set_page(&mut self, p: u32, acc: Access) {
        self.pages.insert(p, acc)
    }

    /// Appends $\mu^\circlearrowleft_{a \dots + n}$ to `out`; addresses wrap modulo $2^{32}$.
    ///
    /// Refines `PVM.Memory.readN`.
    pub fn read_n(&self, a: u32, n: usize, out: &mut Vec<u8>) {
        let mut k: usize = 0;
        while k < n {
            out.push(self.read(a.wrapping_add(k as u32)));
            k += 1;
        }
    }

    /// The little-endian value of the `n` octets at `a` (`n ≤ 8`, so `x * 256` cannot overflow):
    /// $\mathcal{E}_n^{-1}(\mu^\circlearrowleft_{a \dots + n})$.
    ///
    /// Refines `PVM.Num.decodeLE (μ.readN a n)`.
    pub fn load(&self, a: u32, n: usize) -> u64 {
        let mut x: u64 = 0;
        let mut k = n;
        while k > 0 {
            k -= 1;
            x = x * 256 + (self.read(a.wrapping_add(k as u32)) as u64);
        }
        x
    }

    /// Writes $\mathcal{E}_n(v)$, the low `n` octets of `v` little-endian, at `a` (`n ≤ 8`).
    ///
    /// Refines `μ.writeN a (PVM.Num.encodeLE n v)`.
    pub fn store(&mut self, a: u32, n: usize, v: u64) {
        let mut k: usize = 0;
        let mut x = v;
        while k < n {
            self.write(a.wrapping_add(k as u32), (x % 256) as u8);
            x /= 256;
            k += 1;
        }
    }

    /// $\varepsilon^\mu$ (GP eq. (A.9)) for one range of indices $A, \dots, A + n - 1$ that are all read
    /// (`write = false`) or all written (`write = true`), where `start` is $A \bmod 2^{64}$.
    ///
    /// The first index in the range whose address ($\bmod 2^{32}$) is not readable (not writable) is the
    /// least such raw index; it panics if its address is below $2^{16}$, and otherwise faults at its
    /// page's address. The scan moves a page at a time and stops after $2^{32}$ indices, since the
    /// addresses repeat from there.
    ///
    /// Refines `PVM.memoryException μ r w` with `r` or `w` the range and the other empty.
    pub fn memory_exception(&self, start: u64, n: u64, write: bool) -> MemCheck {
        let mut k: u64 = 0;
        while k < n && k < (1u64 << 32) {
            let a = start.wrapping_add(k) as u32;
            let ok = if write { self.writable(a) } else { self.readable(a) };
            if !ok {
                if a < (1u32 << 16) {
                    return MemCheck::Panic;
                }
                return MemCheck::Fault(((a / PAGE_SIZE) * PAGE_SIZE) as u64);
            }
            k += (PAGE_SIZE - a % PAGE_SIZE) as u64;
        }
        MemCheck::Ok
    }
}
