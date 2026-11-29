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

#[cfg(test)]
mod tests {
    use super::*;

    fn check(m: &Memory, start: u64, n: u64, write: bool) -> MemCheck {
        m.memory_exception(start, n, write)
    }

    #[test]
    fn sorted_map_insert_get() {
        let mut s: SortedMap<u8> = SortedMap::new();
        for &k in &[5u32, 1, 9, 3, 7, 0, u32::MAX] {
            s.insert(k, k as u8);
        }
        s.insert(5, 50); // overwrite
        assert_eq!(s.len(), 7);
        for i in 1..s.entries.len() {
            assert!(s.entries[i - 1].0 < s.entries[i].0);
        }
        assert_eq!(s.get(5), Some(50));
        assert_eq!(s.get(u32::MAX), Some(255));
        assert_eq!(s.get(4), None);
        assert_eq!(s.get(10), None);
    }

    #[test]
    fn read_write() {
        let mut m = Memory::empty();
        assert_eq!(m.read(123), 0);
        m.write(123, 7);
        m.write(u32::MAX, 9);
        assert_eq!(m.read(123), 7);
        assert_eq!(m.read(u32::MAX), 9);
        assert_eq!(m.read(124), 0);
        m.write(123, 0); // an explicit zero, as jam-lean's write stores
        assert_eq!(m.read(123), 0);
        assert_eq!(m.bytes.len(), 2);
    }

    #[test]
    fn access_modes() {
        let mut m = Memory::empty();
        m.set_page(1, Access::Read);
        m.set_page(2, Access::Write);
        assert!(!m.readable(4095) && !m.writable(4095));
        assert!(m.readable(4096) && !m.writable(4096));
        assert!(m.readable(8191) && !m.writable(8191));
        assert!(m.readable(8192) && m.writable(8192));
        assert!(!m.readable(12288));
    }

    #[test]
    fn read_n_wraps() {
        let mut m = Memory::empty();
        m.write(u32::MAX, 1);
        m.write(0, 2);
        let mut out = vec![9];
        m.read_n(u32::MAX, 3, &mut out);
        assert_eq!(out, vec![9, 1, 2, 0]);
    }

    #[test]
    fn load_store() {
        let mut m = Memory::empty();
        m.store(100, 8, 0x0102_0304_0506_0708);
        assert_eq!(m.read(100), 0x08);
        assert_eq!(m.read(107), 0x01);
        assert_eq!(m.load(100, 8), 0x0102_0304_0506_0708);
        assert_eq!(m.load(100, 2), 0x0708);
        assert_eq!(m.load(100, 0), 0);
        m.store(200, 2, 0xaabb_ccdd); // only the low 2 octets
        assert_eq!(m.load(200, 4), 0xccdd);
        m.store(u32::MAX, 2, 0x1122); // wraps
        assert_eq!(m.read(u32::MAX), 0x22);
        assert_eq!(m.read(0), 0x11);
        assert_eq!(m.load(u32::MAX, 2), 0x1122);
        m.store(300, 8, u64::MAX);
        assert_eq!(m.load(300, 8), u64::MAX);
    }

    fn mem_with(pages: &[(u32, Access)]) -> Memory {
        let mut m = Memory::empty();
        for &(p, a) in pages {
            m.set_page(p, a);
        }
        m
    }

    #[test]
    fn exception_ok() {
        let m = mem_with(&[(16, Access::Write), (17, Access::Read)]);
        assert!(check(&m, 16 * 4096, 2 * 4096, false) == MemCheck::Ok);
        assert!(check(&m, 16 * 4096, 4096, true) == MemCheck::Ok);
        assert!(check(&m, 0, 0, false) == MemCheck::Ok); // empty range
    }

    #[test]
    fn exception_panic_below_2_16() {
        // Only the low-address check distinguishes this from a fault.
        let m = Memory::empty();
        assert!(check(&m, 65535, 1, false) == MemCheck::Panic);
    }

    #[test]
    fn exception_fault_at_page() {
        let m = Memory::empty();
        assert!(check(&m, 65536 + 5, 1, false) == MemCheck::Fault(65536));
        assert!(check(&m, 65536, 1, false) == MemCheck::Fault(65536)); // the boundary: 2^16 faults
    }

    #[test]
    fn exception_write_needs_writable() {
        // A read-only page: reads pass, writes fault.
        let m = mem_with(&[(16, Access::Read)]);
        assert!(check(&m, 16 * 4096 + 8, 8, false) == MemCheck::Ok);
        assert!(check(&m, 16 * 4096 + 8, 8, true) == MemCheck::Fault(16 * 4096));
    }

    #[test]
    fn exception_first_inaccessible() {
        // Pages 16 and 17 accessible, 18 not, 19 accessible: the first bad index is in page 18.
        let m = mem_with(&[(16, Access::Read), (17, Access::Read), (19, Access::Read)]);
        assert!(check(&m, 16 * 4096 + 100, 4 * 4096, false) == MemCheck::Fault(18 * 4096));
    }

    #[test]
    fn exception_raw_index_wraps() {
        // start = A mod 2^64 for A = 2^64 - 2: indices A, A+1 (addresses 2^32 - 2, 2^32 - 1) then
        // A+2, A+3 (addresses 0, 1). The first bad raw index is A, at page 2^20 - 1, not address 0.
        let m = Memory::empty();
        assert!(check(&m, u64::MAX - 1, 4, false) == MemCheck::Fault((1u64 << 32) - 4096));
        // With the top page accessible, the first bad index is A + 2, at address 0: a panic.
        let m = mem_with(&[((1 << 20) - 1, Access::Read)]);
        assert!(check(&m, u64::MAX - 1, 4, false) == MemCheck::Panic);
    }

    #[test]
    fn exception_long_range_stops() {
        // Every page readable: a range of 2^64 - 1 indices covers each address and is Ok.
        let mut m = Memory::empty();
        let mut p: u32 = 0;
        while p < (1 << 20) {
            m.set_page(p, Access::Read);
            p += 1;
        }
        assert!(check(&m, 12345, u64::MAX, false) == MemCheck::Ok);
        assert!(check(&m, 12345, u64::MAX, true) == MemCheck::Panic);
    }
}
