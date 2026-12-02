//! The PVM memory the native code addresses directly (docs/recompiler-runtime.md §7.1): the
//! $2^{32}$-octet region and the page table (one permission byte per page, `permByte`: 0 = ∅,
//! 1 = R, 2 = W), as ordinary Rust buffers. The trusted call (`NativeCallAt`) hands their
//! addresses to the native code; every read and write here is proved Rust. It implements
//! `jam_pvm::mem::Mem`, so host-call handlers written against that trait run on it unchanged;
//! `Refines.JamRecompRt.native_memOK` proves the trait's contract (`Bridge.Pvm.MemOK`).
//!
//! Invariant: `region.len() == 2^32` and `perms.len() == 2^20`, established by
//! [`NativeMem::new`] and kept by every method (they only overwrite elements).

use jam_pvm::mem::Mem;
use jam_pvm::memory::Perm;

/// $2^{32}$, the size of the region.
pub const REGION_LEN: usize = 1 << 32;

/// $2^{20}$, the number of pages.
pub const PAGES: usize = 1 << 20;

/// The PVM region and its page table.
pub struct NativeMem {
    /// Octet `a` of the PVM address space.
    pub region: Vec<u8>,
    /// The access byte of page `k`.
    pub perms: Vec<u8>,
}

/// The access byte of a mode (`RecompilerCore.permByte`).
pub fn perm_byte(p: Perm) -> u8 {
    match p {
        Perm::None => 0,
        Perm::Read => 1,
        Perm::Write => 2,
    }
}

impl NativeMem {
    /// The empty memory: every octet 0, every page inaccessible.
    pub fn new() -> NativeMem {
        NativeMem { region: vec![0u8; REGION_LEN], perms: vec![0u8; PAGES] }
    }
}

impl Mem for NativeMem {
    fn read(&self, a: u32) -> u8 {
        self.region[a as usize]
    }
    fn write(&mut self, a: u32, v: u8) {
        self.region[a as usize] = v;
    }
    fn readable(&self, a: u32) -> bool {
        self.perms[(a / 4096) as usize] != 0
    }
    fn writable(&self, a: u32) -> bool {
        self.perms[(a / 4096) as usize] == 2
    }
    fn set_page(&mut self, a: u32, perm: Perm) {
        self.perms[(a / 4096) as usize] = perm_byte(perm);
    }
    fn count_writable_pages(&self, a: u64, b: u64) -> u64 {
        let mut c: u64 = 0;
        let mut p = a;
        while p < b && p < (1u64 << 20) {
            if self.perms[p as usize] == 2 {
                c += 1;
            }
            p += 1;
        }
        c
    }
}
