//! The memory a host-call handler sees (GP §4.7 eq. `pvmmemory`; jam-lean's `PVM.Memory`), as a
//! trait: the five operations on PVM RAM $\mu$ a handler may use. The page memory
//! [`crate::memory::Memory`] is one instance; the recompiler runtime's native region is another.
//! A handler written against [`Mem`] (`impl<M: Mem> Host<M>`) serves both, and its proof is done
//! once for every instance meeting the contract `Bridge.Pvm.MemOK` (`lean/Bridge/JamPvm/Mem.lean`).
//!
//! The generic helpers below are built from the trait's methods only, and proved once from
//! `MemOK` in `lean/Refines/JamPvm/Mem.lean`.

use crate::memory::{Memory, Perm, PAGE_SIZE};

/// PVM RAM as a handler sees it.
pub trait Mem {
    /// $\mu^\circlearrowleft_a$. Refines `PVM.Memory.read`.
    fn read(&self, a: u32) -> u8;
    /// $\mu'^\circlearrowleft_a = v$. Refines `PVM.Memory.write`.
    fn write(&mut self, a: u32, v: u8);
    /// $a \in \mathbb{V}_\mu$. Refines `PVM.Memory.readable`.
    fn readable(&self, a: u32) -> bool;
    /// $a \in \mathbb{V}^\ast_\mu$. Refines `PVM.Memory.writable`.
    fn writable(&self, a: u32) -> bool;
    /// Sets the access mode of the page holding `a`. Refines `μ.setPages (a / 4096) 1 acc`.
    fn set_page(&mut self, a: u32, perm: Perm);
    /// The number of writable pages among the page indices $a, \dots, b - 1$, for $b \le 2^{20}$
    /// (`grow_heap`'s count). Equal to one `writable` query per page; the page memory walks its
    /// permission directories and skips the empty ones.
    fn count_writable_pages(&self, a: u64, b: u64) -> u64;
}

impl Mem for Memory {
    fn read(&self, a: u32) -> u8 {
        Memory::read(self, a)
    }
    fn write(&mut self, a: u32, v: u8) {
        Memory::write(self, a, v)
    }
    fn readable(&self, a: u32) -> bool {
        Memory::readable(self, a)
    }
    fn writable(&self, a: u32) -> bool {
        Memory::writable(self, a)
    }
    fn set_page(&mut self, a: u32, perm: Perm) {
        Memory::set_page(self, a, perm)
    }
    fn count_writable_pages(&self, a: u64, b: u64) -> u64 {
        Memory::count_writable_pages(self, a, b)
    }
}

/// Appends $\mu^\circlearrowleft_{a \dots + n}$ to `out`; addresses wrap modulo $2^{32}$.
///
/// Refines `PVM.Memory.readN`.
pub fn read_n<M: Mem>(m: &M, a: u32, n: usize, out: &mut Vec<u8>) {
    let mut k: usize = 0;
    while k < n {
        out.push(m.read(a.wrapping_add(k as u32)));
        k += 1;
    }
}

/// $\mu'^\circlearrowleft_{a \dots + |bs|} = bs$; addresses wrap modulo $2^{32}$.
///
/// Refines `PVM.Memory.writeN`.
pub fn write_n<M: Mem>(m: &mut M, a: u32, bs: &[u8]) {
    let mut k: usize = 0;
    while k < bs.len() {
        m.write(a.wrapping_add(k as u32), bs[k]);
        k += 1;
    }
}

/// Sets the access mode of the pages `first, …, first + count − 1` (`(first + count) · 𝖹_P ≤ 2^32`).
///
/// Refines `PVM.Memory.setPages`.
pub fn set_pages<M: Mem>(m: &mut M, first: u32, count: u32, acc: Perm) {
    let mut k: u32 = 0;
    while k < count {
        m.set_page((first + k) * PAGE_SIZE, acc);
        k += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The reference count: one `writable` query per page.
    fn count_writable_by_query<M: Mem>(m: &M, a: u64, b: u64) -> u64 {
        let mut c: u64 = 0;
        let mut p = a;
        while p < b {
            if m.writable((p * PAGE_SIZE as u64) as u32) {
                c += 1;
            }
            p += 1;
        }
        c
    }

    /// `write_n` then `read_n` through the trait, wrapping past 2^32, agree with the inherent
    /// methods of the page memory.
    #[test]
    fn helpers_agree_with_memory() {
        let mut m = Memory::empty();
        Mem::set_page(&mut m, 0xFFFF_F000, Perm::Write);
        write_n(&mut m, 0xFFFF_FFFE, &[1, 2, 3, 4]);
        let mut out = Vec::new();
        read_n(&m, 0xFFFF_FFFE, 4, &mut out);
        assert_eq!(out, vec![1, 2, 3, 4]);
        let mut out2 = Vec::new();
        m.read_n(0xFFFF_FFFE, 4, &mut out2);
        assert_eq!(out, out2);
        assert!(Mem::writable(&m, 0xFFFF_FFFF) && !Mem::readable(&m, 0x1000));
        assert_eq!(Mem::read(&m, 1), 4);
    }

    /// The page memory's directory walk agrees with the per-page queries on windows that start,
    /// end and skip inside and across empty and allocated directories.
    #[test]
    fn count_writable_pages_agrees_with_queries() {
        let mut m = Memory::empty();
        for p in [0u32, 1, 1023, 1024, 2047, 5000, 5001, (1 << 20) - 1] {
            Mem::set_page(&mut m, p * PAGE_SIZE, Perm::Write);
        }
        Mem::set_page(&mut m, 3 * PAGE_SIZE, Perm::Read);
        Mem::set_page(&mut m, 4096 * PAGE_SIZE, Perm::Read);
        let bounds = [0u64, 1, 2, 3, 1023, 1024, 1025, 2047, 2048, 4096, 4097, 5000, 5001, 5002, (1 << 20) - 1, 1 << 20];
        for &a in &bounds {
            for &b in &bounds {
                assert_eq!(m.count_writable_pages(a, b), count_writable_by_query(&m, a, b), "a = {a}, b = {b}");
            }
        }
    }

    /// An empty memory has no writable page in the whole address space.
    #[test]
    fn count_writable_pages_empty_memory() {
        assert_eq!(Memory::empty().count_writable_pages(0, 1 << 20), 0);
    }
}
