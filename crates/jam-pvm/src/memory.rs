//! The PVM memory $\mu$ (GP §4.7 eq. `pvmmemory`, §A.4; jam-lean's `PVM.Memory`): octet reads and
//! writes, page access modes, the loads and stores of §A.5 and the memory-access exception
//! $\varepsilon^\mu$ (GP eq. (A.9), jam-lean's `PVM.memoryException`). Proved in
//! `lean/Refines/JamPvm/Memory.lean`.
//!
//! The layout: two two-level tables over the $2^{20}$ pages, each $2^{10}$ directories of $2^{10}$
//! entries, a directory allocated on first use:
//! - `perm_dirs`: one access byte per page; an absent directory means all its pages are inaccessible;
//! - `dirs`: for each page, its $\mathsf{Z}_P$ octets, allocated on the first write to the page.
//!
//! Every table has at most $2^{12}$ entries. Aeneas's Lean model of a vector or array is a list, so
//! large tables would make the generated Lean too slow for the differential test, and the
//! $2^{10}$-entry tables are built with `vec![Slot::Empty; n]`, which Aeneas models directly.
//!
//! jam-lean's `write` stores explicit zeros: its RAM tells an octet written as 0 apart from one never
//! written. So each page also keeps `mark`, which records the offsets written. An unmarked octet is 0,
//! so `read` never looks at `mark`. The bridge reads `mark[o]` as "jam-lean's map has an entry here",
//! and the theorems are exact equalities.
//!
//! Invariant (`MemInv` in `lean/Bridge/JamPvm/Memory.lean`): both top tables and every allocated
//! directory have $2^{10}$ entries; an allocated permission directory has an accessible page (setting
//! the last one inaccessible frees the directory); an allocated octet directory has an allocated
//! page; an allocated page has a marked octet and holds 0 at every unmarked one. [`Memory::empty`]
//! establishes it and every operation keeps it.

/// $\varepsilon^\mu$ (GP eq. (A.9)): no exception, a panic (☇), or a page fault at the given address.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum MemCheck {
    Ok,
    Panic,
    Fault(u64),
}


/// $\mathsf{Z}_P = 2^{12}$, the page size.
pub const PAGE_SIZE: u32 = 4096;

/// $2^{10}$ pages per directory, $2^{10}$ directories.
pub const DIR_PAGES: u32 = 1024;

/// A page's access mode: inaccessible ($\emptyset$), $R$ (read-only) or $W$ (read-write). One byte,
/// with a fixed encoding.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Perm {
    None = 0,
    Read = 1,
    Write = 2,
}

/// A table entry: empty, or an allocated `T`. (Not `Option<Box<T>>`: `vec![None; n]` would clone
/// through core's `Option::clone`, which Aeneas does not model; this type's derived `Clone` is ours.)
#[derive(Clone)]
pub enum Slot<T> {
    Empty,
    Full(Box<T>),
}

/// The access modes of $2^{10}$ consecutive pages.
#[derive(Clone)]
pub struct PermDir {
    perms: [Perm; 1024],
}

/// The octets of one page, and the offsets written (jam-lean's explicit entries).
#[derive(Clone)]
pub struct Page {
    data: [u8; 4096],
    mark: [bool; 4096],
}

/// The octets of $2^{10}$ consecutive pages (4 MiB of address space), each allocated on first write.
#[derive(Clone)]
pub struct Dir {
    pages: Vec<Slot<Page>>,
}

/// PVM RAM $\mu$, page by page.
pub struct Memory {
    perm_dirs: Vec<Slot<PermDir>>,
    dirs: Vec<Slot<Dir>>,
}

/// A fresh page holding `v` at offset `o` (written) and 0 elsewhere (unwritten).
fn new_page(o: usize, v: u8) -> Box<Page> {
    let mut pg = Box::new(Page { data: [0; 4096], mark: [false; 4096] });
    pg.data[o] = v;
    pg.mark[o] = true;
    pg
}

/// A directory with no page allocated.
fn new_dir() -> Box<Dir> {
    Box::new(Dir { pages: vec![Slot::Empty; DIR_PAGES as usize] })
}

/// Whether every page of a permission directory is inaccessible.
fn all_none(perms: &[Perm; 1024]) -> bool {
    let mut k: usize = 0;
    while k < 1024 {
        match perms[k] {
            Perm::None => {}
            _ => return false,
        }
        k += 1;
    }
    true
}

/// The directory and the page within it of address `a`.
fn dir_of(a: u32) -> usize {
    (a / (PAGE_SIZE * DIR_PAGES)) as usize
}

fn page_in_dir(a: u32) -> usize {
    ((a / PAGE_SIZE) % DIR_PAGES) as usize
}

impl Memory {
    /// The empty RAM: every octet 0, every page inaccessible.
    ///
    /// Refines `PVM.Memory.empty`.
    pub fn empty() -> Memory {
        Memory {
            perm_dirs: vec![Slot::Empty; DIR_PAGES as usize],
            dirs: vec![Slot::Empty; DIR_PAGES as usize],
        }
    }

    /// The page holding address `a`, if allocated.
    fn page(&self, a: u32) -> Option<&Page> {
        match &self.dirs[dir_of(a)] {
            Slot::Empty => None,
            Slot::Full(d) => match &d.pages[page_in_dir(a)] {
                Slot::Empty => None,
                Slot::Full(pg) => Some(pg),
            },
        }
    }

    /// The access mode of the page holding `a`.
    fn perm(&self, a: u32) -> Perm {
        match &self.perm_dirs[dir_of(a)] {
            Slot::Empty => Perm::None,
            Slot::Full(d) => d.perms[page_in_dir(a)],
        }
    }

    /// $\mu^\circlearrowleft_a$, the octet at `a`.
    ///
    /// Refines `PVM.Memory.read`.
    pub fn read(&self, a: u32) -> u8 {
        match self.page(a) {
            None => 0,
            Some(pg) => pg.data[(a % PAGE_SIZE) as usize],
        }
    }

    /// $\mu'^\circlearrowleft_a = v$, stored as an explicit entry (zeros included), as jam-lean's
    /// `write` does.
    ///
    /// Refines `PVM.Memory.write`.
    pub fn write(&mut self, a: u32, v: u8) {
        let j = page_in_dir(a);
        let o = (a % PAGE_SIZE) as usize;
        match &mut self.dirs[dir_of(a)] {
            Slot::Full(d) => match &mut d.pages[j] {
                Slot::Full(pg) => {
                    pg.data[o] = v;
                    pg.mark[o] = true;
                }
                Slot::Empty => d.pages[j] = Slot::Full(new_page(o, v)),
            },
            Slot::Empty => {
                let mut d = new_dir();
                d.pages[j] = Slot::Full(new_page(o, v));
                self.dirs[dir_of(a)] = Slot::Full(d);
            }
        }
    }

    /// $a \in \mathbb{V}_\mu$: the page of `a` is accessible.
    ///
    /// Refines `PVM.Memory.readable`.
    pub fn readable(&self, a: u32) -> bool {
        match self.perm(a) {
            Perm::None => false,
            _ => true,
        }
    }

    /// The number of writable pages among the page indices $a, \dots, b - 1$, below $2^{20}$: a walk over
    /// the permission directories that skips a whole directory of $2^{10}$ pages when it is empty (no
    /// accessible page). Proved to be jam-lean's count for $b \le 2^{20}$
    /// (`Refines.JamPvm.count_writable_pages_loop_spec`, `memory_memOK`).
    pub fn count_writable_pages(&self, a: u64, b: u64) -> u64 {
        let mut c: u64 = 0;
        let mut p = a;
        while p < b && p < (1u64 << 20) {
            match &self.perm_dirs[(p / DIR_PAGES as u64) as usize] {
                Slot::Empty => {
                    p = (p / DIR_PAGES as u64 + 1) * DIR_PAGES as u64;
                }
                Slot::Full(d) => {
                    if let Perm::Write = d.perms[(p % DIR_PAGES as u64) as usize] {
                        c += 1;
                    }
                    p += 1;
                }
            }
        }
        c
    }

    /// $a \in \mathbb{V}^\ast_\mu$: the page of `a` is writable.
    ///
    /// Refines `PVM.Memory.writable`.
    pub fn writable(&self, a: u32) -> bool {
        match self.perm(a) {
            Perm::Write => true,
            _ => false,
        }
    }

    /// Sets the access mode of the page holding address `a`, page $\lfloor a / \mathsf{Z}_P \rfloor$. Taking
    /// an address rather than a page index keeps the page below $2^{20}$ by its type.
    ///
    /// Refines `μ.setPages (a / 4096) 1 acc`.
    ///
    /// The permission directory is allocated by the first page set accessible in it, and freed when
    /// its last accessible page is set inaccessible.
    pub fn set_page(&mut self, a: u32, perm: Perm) {
        let di = dir_of(a);
        let j = page_in_dir(a);
        match &mut self.perm_dirs[di] {
            Slot::Full(d) => {
                d.perms[j] = perm;
                if all_none(&d.perms) {
                    self.perm_dirs[di] = Slot::Empty;
                }
            }
            Slot::Empty => match perm {
                Perm::None => {}
                _ => {
                    let mut d = Box::new(PermDir { perms: [Perm::None; 1024] });
                    d.perms[j] = perm;
                    self.perm_dirs[di] = Slot::Full(d);
                }
            },
        }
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

    /// The little-endian value of the `n` octets at `a` (`n ≤ 8`):
    /// $\mathcal{E}_n^{-1}(\mu^\circlearrowleft_{a \dots + n})$. Within one page it reads the page's
    /// array directly; across a page boundary (or past $2^{32}$) it reads octet by octet.
    ///
    /// Refines `PVM.Num.decodeLE (μ.readN a n)`.
    pub fn load(&self, a: u32, n: usize) -> u64 {
        let o = (a % PAGE_SIZE) as usize;
        let mut x: u64 = 0;
        let mut k = n;
        if n <= (PAGE_SIZE as usize) - o {
            match self.page(a) {
                None => 0,
                Some(pg) => {
                    while k > 0 {
                        k -= 1;
                        x = x * 256 + (pg.data[o + k] as u64);
                    }
                    x
                }
            }
        } else {
            while k > 0 {
                k -= 1;
                x = x * 256 + (self.read(a.wrapping_add(k as u32)) as u64);
            }
            x
        }
    }

    /// Writes $\mathcal{E}_n(v)$, the low `n` octets of `v` little-endian, at `a` (past 8 octets,
    /// zeros). Within one allocated page it writes the page's arrays directly; otherwise octet by
    /// octet through [`Memory::write`].
    ///
    /// Refines `μ.writeN a (PVM.Num.encodeLE n v)`.
    pub fn store(&mut self, a: u32, n: usize, v: u64) {
        let o = (a % PAGE_SIZE) as usize;
        let mut k: usize = 0;
        let mut x = v;
        if n <= (PAGE_SIZE as usize) - o {
            match &mut self.dirs[dir_of(a)] {
                Slot::Full(d) => match &mut d.pages[page_in_dir(a)] {
                    Slot::Full(pg) => {
                        while k < n {
                            pg.data[o + k] = (x % 256) as u8;
                            pg.mark[o + k] = true;
                            x /= 256;
                            k += 1;
                        }
                        return;
                    }
                    Slot::Empty => {}
                },
                Slot::Empty => {}
            }
        }
        while k < n {
            self.write(a.wrapping_add(k as u32), (x % 256) as u8);
            x /= 256;
            k += 1;
        }
    }

    /// $\varepsilon^\mu$ (GP eq. (A.9)) for one range of indices $A, \dots, A + n - 1$ that are all read
    /// (`write = false`) or all written (`write = true`), where `start` is $A \bmod 2^{64}$: the first
    /// index whose address ($\bmod 2^{32}$) is not readable (not writable) panics if its address is
    /// below $2^{16}$, and otherwise faults at its page's address. The scan moves a page at a time and
    /// stops after $2^{32}$ indices.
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
    use std::collections::BTreeMap;

    /// The entries jam-lean's octet map would hold: `(address, octet)` for each marked offset.
    fn entries(m: &Memory) -> Vec<(u32, u8)> {
        let mut out = Vec::new();
        for p in 0..(1usize << 20) {
            if let Some(pg) = m.page((p * 4096) as u32) {
                for o in 0..4096 {
                    if pg.mark[o] {
                        out.push(((p * 4096 + o) as u32, pg.data[o]));
                    }
                }
            }
        }
        out
    }

    /// The invariant `MemInv`.
    fn inv(m: &Memory) -> bool {
        let page_ok = |pg: &Page| (0..4096).all(|o| pg.mark[o] || pg.data[o] == 0) && pg.mark.iter().any(|&b| b);
        let full = |s: &Slot<Page>| matches!(s, Slot::Full(_));
        m.perm_dirs.len() == DIR_PAGES as usize
            && m.perm_dirs.iter().all(|d| match d {
                Slot::Empty => true,
                Slot::Full(d) => !all_none(&d.perms),
            })
            && m.dirs.len() == DIR_PAGES as usize
            && m.dirs.iter().all(|d| match d {
                Slot::Empty => true,
                Slot::Full(d) => {
                    d.pages.len() == DIR_PAGES as usize
                        && d.pages.iter().any(full)
                        && d.pages.iter().all(|s| match s {
                            Slot::Empty => true,
                            Slot::Full(pg) => page_ok(pg),
                        })
                }
            })
    }

    #[test]
    fn empty_is_empty() {
        let m = Memory::empty();
        assert!(inv(&m));
        assert!(entries(&m).is_empty());
        assert!(!m.readable(0) && !m.readable(u32::MAX));
        assert_eq!(m.read(12345), 0);
    }

    #[test]
    fn read_write_explicit_zero() {
        let mut m = Memory::empty();
        m.write(123, 7);
        m.write(u32::MAX, 9);
        assert_eq!((m.read(123), m.read(u32::MAX), m.read(124)), (7, 9, 0));
        // An explicit zero is an entry, as in jam-lean; an unwritten octet of an allocated page is not.
        m.write(123, 0);
        assert_eq!(m.read(123), 0);
        assert_eq!(entries(&m), vec![(123, 0), (u32::MAX, 9)]);
        assert!(inv(&m));
    }

    #[test]
    fn access_modes_and_erase() {
        let mut m = Memory::empty();
        m.set_page(4096, Perm::Read);
        m.set_page(8192 + 77, Perm::Write); // any address in the page
        assert!(!m.readable(4095) && !m.writable(4095));
        assert!(m.readable(4096) && !m.writable(4096));
        assert!(m.readable(8192) && m.writable(8192));
        m.set_page(8192, Perm::None); // jam-lean's setPages with ∅ erases
        assert!(!m.readable(8192) && !m.writable(8192));
        assert!(inv(&m));
        // Setting the last accessible page of a directory inaccessible frees the directory.
        m.set_page(4096, Perm::None);
        assert!(matches!(m.perm_dirs[0], Slot::Empty));
        // Setting a page inaccessible in a free directory allocates nothing.
        m.set_page(5 << 22, Perm::None);
        assert!(matches!(m.perm_dirs[5], Slot::Empty));
        assert!(inv(&m));
        m.set_page(u32::MAX, Perm::Read); // the last page
        assert!(m.readable(u32::MAX - 4095) && !m.readable(u32::MAX - 4096));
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
    fn load_store_fast_and_slow() {
        let mut m = Memory::empty();
        // Slow store (page not allocated), then fast load.
        m.store(100, 8, 0x0102_0304_0506_0708);
        assert_eq!((m.read(100), m.read(107)), (0x08, 0x01));
        assert_eq!(m.load(100, 8), 0x0102_0304_0506_0708);
        assert_eq!(m.load(100, 2), 0x0708);
        assert_eq!(m.load(100, 0), 0);
        // Fast store into the now-allocated page: only the low 2 octets.
        m.store(200, 2, 0xaabb_ccdd);
        assert_eq!(m.load(200, 4), 0xccdd);
        // Across a page boundary: slow path both ways.
        m.store(4094, 4, 0x1122_3344);
        assert_eq!((m.read(4094), m.read(4097)), (0x44, 0x11));
        assert_eq!(m.load(4094, 4), 0x1122_3344);
        // The last offset of a page fits the fast path exactly.
        m.store(4095, 1, 0x55);
        assert_eq!(m.load(4095, 1), 0x55);
        // Wrapping past 2^32.
        m.store(u32::MAX, 2, 0x1122);
        assert_eq!((m.read(u32::MAX), m.read(0)), (0x22, 0x11));
        assert_eq!(m.load(u32::MAX, 2), 0x1122);
        // A load from an unallocated page is 0.
        assert_eq!(m.load(50 * 4096, 8), 0);
        // A zero-octet store allocates nothing.
        m.store(70 * 4096, 0, 0xff);
        assert!(m.page(70 * 4096).is_none());
        assert!(inv(&m));
        // Past 8 octets, zeros.
        m.store(300, 10, u64::MAX);
        assert_eq!((m.read(307), m.read(308), m.read(309)), (0xff, 0, 0));
        // All-ones value on the slow path (unallocated page): each octet is the low 8 bits.
        m.store(90 * 4096 + 1, 8, u64::MAX);
        assert_eq!(m.load(90 * 4096 + 1, 8), u64::MAX);
        assert!(entries(&m).iter().any(|&(a, v)| a == 309 && v == 0));
        assert!(inv(&m));
    }

    #[test]
    fn exceptions() {
        let mut m = Memory::empty();
        m.set_page(16 * 4096, Perm::Write);
        m.set_page(17 * 4096, Perm::Read);
        m.set_page(19 * 4096, Perm::Read);
        assert!(m.memory_exception(16 * 4096, 2 * 4096, false) == MemCheck::Ok);
        assert!(m.memory_exception(16 * 4096, 4096, true) == MemCheck::Ok);
        assert!(m.memory_exception(0, 0, false) == MemCheck::Ok);
        assert!(m.memory_exception(65535, 1, false) == MemCheck::Panic);
        assert!(m.memory_exception(17 * 4096 + 8, 8, true) == MemCheck::Fault(17 * 4096));
        assert!(m.memory_exception(16 * 4096 + 100, 4 * 4096, false) == MemCheck::Fault(18 * 4096));
        let e = Memory::empty();
        assert!(e.memory_exception(65536 + 5, 1, false) == MemCheck::Fault(65536));
        assert!(e.memory_exception(65536, 1, false) == MemCheck::Fault(65536)); // 2^16 faults
        assert!(e.memory_exception(u64::MAX - 1, 4, false) == MemCheck::Fault((1u64 << 32) - 4096));
    }

    /// A deterministic generator for the differential test.
    struct Lcg(u64);
    impl Lcg {
        fn next(&mut self) -> u64 {
            self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let mut z = self.0;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
            z ^= z >> 31;
            z >> 16
        }
    }

    /// A direct model of jam-lean's `Memory`: octets by address and access modes by page, as maps.
    struct Model {
        bytes: BTreeMap<u32, u8>,
        pages: BTreeMap<u32, Perm>,
    }
    impl Model {
        fn read(&self, a: u32) -> u8 {
            *self.bytes.get(&a).unwrap_or(&0)
        }
        fn readable(&self, a: u32) -> bool {
            self.pages.contains_key(&(a / 4096))
        }
        fn writable(&self, a: u32) -> bool {
            self.pages.get(&(a / 4096)) == Some(&Perm::Write)
        }
    }

    /// Random operations on `Memory` and on the map model agree on every observation, and the
    /// octets `Memory` marks are exactly the model's entries.
    #[test]
    fn agrees_with_map_model() {
        let mut rng = Lcg(42);
        let mut p = Memory::empty();
        let mut q = Model { bytes: BTreeMap::new(), pages: BTreeMap::new() };
        // Addresses clustered near a few page boundaries, including the wrap at 2^32.
        let bases: [u32; 4] = [0, 16 * 4096, 0x7fff_f000, u32::MAX - 4095];
        let addr = |r: &mut Lcg| bases[(r.next() % 4) as usize].wrapping_add((r.next() % 8192) as u32);
        for _ in 0..4000 {
            match rng.next() % 6 {
                0 => {
                    let (a, v) = (addr(&mut rng), (rng.next() % 3) as u8);
                    p.write(a, v);
                    q.bytes.insert(a, v);
                }
                1 => {
                    let (a, n, v) = (addr(&mut rng), (rng.next() % 10) as usize, rng.next());
                    p.store(a, n, v);
                    for k in 0..n {
                        let b = if k < 8 { (v >> (8 * k)) as u8 } else { 0 };
                        q.bytes.insert(a.wrapping_add(k as u32), b);
                    }
                }
                2 => {
                    let a = addr(&mut rng);
                    let perm = match rng.next() % 3 {
                        0 => Perm::Read,
                        1 => Perm::Write,
                        _ => Perm::None,
                    };
                    p.set_page(a, perm);
                    if perm == Perm::None {
                        q.pages.remove(&(a / 4096));
                    } else {
                        q.pages.insert(a / 4096, perm);
                    }
                }
                3 => {
                    let (a, n) = (addr(&mut rng), (rng.next() % 9) as usize);
                    let want = (0..n).rev().fold(0u64, |x, k| x * 256 + q.read(a.wrapping_add(k as u32)) as u64);
                    assert_eq!(p.load(a, n), want);
                }
                4 => {
                    let (s, n, w) = (rng.next(), rng.next() % 20000, rng.next() % 2 == 0);
                    let s = (bases[(s % 4) as usize] as u64).wrapping_add(s % 8192);
                    // The model's ε^μ: the first index (raw) whose address is not accessible.
                    let want = (0..n)
                        .map(|k| s.wrapping_add(k) as u32)
                        .find(|&a| !(if w { q.writable(a) } else { q.readable(a) }))
                        .map_or(MemCheck::Ok, |a| {
                            if a < 65536 { MemCheck::Panic } else { MemCheck::Fault((a / 4096 * 4096) as u64) }
                        });
                    assert!(p.memory_exception(s, n, w) == want);
                }
                _ => {
                    let a = addr(&mut rng);
                    assert_eq!(p.read(a), q.read(a));
                    assert_eq!(p.readable(a), q.readable(a));
                    assert_eq!(p.writable(a), q.writable(a));
                }
            }
        }
        assert_eq!(entries(&p), q.bytes.into_iter().collect::<Vec<_>>());
        assert!(inv(&p));
    }
}
