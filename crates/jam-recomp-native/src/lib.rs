//! The recompiler runtime's **trusted** native part (docs/recompiler-runtime.md, piece 4;
//! docs/spike-binary.md §6): the entry trampoline and the call into native code. Built only on
//! AArch64; on other targets the crate is empty.
//!
//! What is proved about it, over LNSym, of the compiled machine words (`lean-isa/BinarySpike/`):
//! * `BinarySpike.Trampoline.tramp_enter`: from an AAPCS64 call of `jam_trampoline(bases,
//!   call_addr)`, the run reaches `call_addr` with X20–X23 = `bases[0..4]`, X24 = the address of its
//!   return label (`exit_addr()`), the caller's x19–x30 saved in a 96-byte frame, and the frame's address in
//!   context word 20 (`bases[3] + 160`).
//! * `BinarySpike.Trampoline.tramp_return`: from any state at the return label with X23 = the
//!   context base, its word 20 and the frame intact, the run returns to the caller (AAPCS64).
//!
//! The bases array is `[PVM region, page table, djump table, context block]`. The context block
//! must have at least 21 words: word 20 holds the saved stack pointer (words ≥ 20 are outside the
//! words the native code may write).

#![cfg_attr(not(test), no_std)]

#[cfg(target_arch = "aarch64")]
core::arch::global_asm!(
    ".text",
    ".balign 4",
    ".globl jam_trampoline",
    ".type jam_trampoline,%function",
    "jam_trampoline:",
    "stp x29, x30, [sp, #-96]!",
    "mov x29, sp",
    "stp x19, x20, [sp, #16]",
    "stp x21, x22, [sp, #32]",
    "stp x23, x24, [sp, #48]",
    "stp x25, x26, [sp, #64]",
    "stp x27, x28, [sp, #80]",
    "ldp x20, x21, [x0]",
    "ldp x22, x23, [x0, #16]",
    "mov x9, sp",
    "str x9, [x23, #160]",
    "adr x24, 1f",
    "br x1",
    "1:",
    "ldr x9, [x23, #160]",
    "mov sp, x9",
    "ldp x19, x20, [sp, #16]",
    "ldp x21, x22, [sp, #32]",
    "ldp x23, x24, [sp, #48]",
    "ldp x25, x26, [sp, #64]",
    "ldp x27, x28, [sp, #80]",
    "ldp x29, x30, [sp], #96",
    "ret",
    ".size jam_trampoline, .-jam_trampoline",
);

#[cfg(target_arch = "aarch64")]
extern "C" {
    fn jam_trampoline(bases: *const u64, call_addr: u64);
}

/// Byte offset of the trampoline's return label (label `1`) from `jam_trampoline`: 13
/// instructions precede it. `tramp_enter` proves X24 = entry + `EXIT_OFFSET`.
pub const EXIT_OFFSET: u64 = 52;

/// The address native code returns to (`Layout.exitAddr`): the trampoline's label `1`.
#[cfg(target_arch = "aarch64")]
pub fn exit_addr() -> u64 {
    jam_trampoline as *const () as usize as u64 + EXIT_OFFSET
}

/// One native call: the trampoline with `bases = [region, page table, djump table, context]` and
/// the entry stub's address.
///
/// # Safety
/// `call_addr` must be the entry stub of code installed by `ExecBuf`, placed (by the proved
/// `place`) against these bases; the four buffers must be live for the call, and the context
/// block must have at least 21 words.
#[cfg(target_arch = "aarch64")]
pub unsafe fn call(bases: &[u64; 4], call_addr: u64) {
    jam_trampoline(bases.as_ptr(), call_addr)
}

/// The page size the code buffer is rounded to (4 KiB; also correct on 16 KiB-page kernels for
/// `mmap`'s length, which the kernel rounds up).
pub const PAGE: usize = 4096;

/// `n` rounded up to a whole number of pages; `None` if `n = 0` (`mmap` rejects a zero length) or
/// if the rounding overflows. Proved at binary level (`BinarySpike.ExecBuf.page_len_binary`).
#[inline(never)]
pub fn page_len(n: usize) -> Option<usize> {
    if n == 0 {
        return None;
    }
    n.checked_add(PAGE - 1).map(|m| m / PAGE * PAGE)
}

/// Copies `src` to `dst`, one byte at a time. The writes are volatile so that the loop stays a
/// loop (no `memcpy` call). Proved at binary level (`BinarySpike.ExecBuf.copy_bytes_binary`).
///
/// # Safety
/// `dst .. dst + src.len()` must be writable and disjoint from `src`.
#[inline(never)]
pub unsafe fn copy_bytes(dst: *mut u8, src: &[u8]) {
    let mut i = 0;
    while i < src.len() {
        core::ptr::write_volatile(dst.add(i), src[i]);
        i += 1;
    }
}

/// A buffer's address as the `u64` the bases array holds.
pub fn ptr_u64<T>(p: *const T) -> u64 {
    p as usize as u64
}

/// An executable copy of a code image: anonymous pages mapped read-write, filled by
/// `copy_bytes`, then switched to read-execute (never written again) and the instruction cache
/// synchronised.
///
/// Trusted (README, trusted base): `mmap`, `mprotect`, `munmap` and `__clear_cache` meet their
/// documented contracts, and the code is executed only on the thread that ran `ExecBuf::new`.
/// Proved: `page_len` and `copy_bytes` (above).
#[cfg(target_arch = "aarch64")]
pub struct ExecBuf {
    ptr: *mut u8,
    len: usize,
}

#[cfg(target_arch = "aarch64")]
extern "C" {
    /// The compiler runtime's cache maintenance for `[start, end)` (DC CVAU / IC IVAU / ISB).
    fn __clear_cache(start: *mut core::ffi::c_char, end: *mut core::ffi::c_char);
}

#[cfg(target_arch = "aarch64")]
impl ExecBuf {
    /// Maps `code` executable; `None` if `code` is empty or the OS refuses.
    pub fn new(code: &[u8]) -> Option<ExecBuf> {
        let len = page_len(code.len())?;
        // SAFETY: an anonymous private mapping at an address the kernel picks; on success
        // `[p, p + len)` is fresh, writable and disjoint from every live allocation, so from `code`.
        unsafe {
            let p = libc::mmap(
                core::ptr::null_mut(),
                len,
                libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
                -1,
                0,
            );
            if p == libc::MAP_FAILED {
                return None;
            }
            let p = p as *mut u8;
            copy_bytes(p, code);
            if libc::mprotect(
                p as *mut libc::c_void,
                len,
                libc::PROT_READ | libc::PROT_EXEC,
            ) != 0
            {
                libc::munmap(p as *mut libc::c_void, len);
                return None;
            }
            __clear_cache(
                p as *mut core::ffi::c_char,
                p.add(code.len()) as *mut core::ffi::c_char,
            );
            Some(ExecBuf { ptr: p, len })
        }
    }

    /// The code's base address (`Layout.codeBase`).
    pub fn addr(&self) -> u64 {
        ptr_u64(self.ptr)
    }
}

#[cfg(target_arch = "aarch64")]
impl Drop for ExecBuf {
    fn drop(&mut self) {
        // SAFETY: `[ptr, ptr + len)` is the mapping `new` made, unmapped once.
        unsafe {
            libc::munmap(self.ptr as *mut libc::c_void, self.len);
        }
    }
}

/// `install`'s half of the runtime: maps the code and returns `(code base, exit address)`.
/// Aborts the process if the code cannot be mapped (decision D-a): an abort is a process-level
/// failure, never a wrong result. The buffer is kept alive in `slot`; installing again drops
/// the previous code.
#[cfg(target_arch = "aarch64")]
pub fn install(slot: &mut Option<ExecBuf>, code: &[u8]) -> (u64, u64) {
    match ExecBuf::new(code) {
        Some(b) => {
            let cb = b.addr();
            *slot = Some(b);
            (cb, exit_addr())
        }
        // SAFETY: `abort` has no preconditions.
        None => unsafe { libc::abort() },
    }
}

/// The runtime the host loop and `Ψ_M` run on (`jam_recomp_rt::host_loop::Call`,
/// `jam_recomp_rt::psi_m::Runtime`; their contracts are `NativeCallAt` and `NativeRuntime′`). It
/// holds the installed code; installing again replaces (and unmaps) the previous code.
#[cfg(target_arch = "aarch64")]
#[derive(Default)]
pub struct NativeRuntime {
    code: Option<ExecBuf>,
}

#[cfg(target_arch = "aarch64")]
impl jam_recomp_rt::host_loop::Call for NativeRuntime {
    /// The bases are the buffers' actual addresses, `[region, page table, djump table, context]`,
    /// and `call_addr` is the entry stub (`Placed::call`).
    fn call(
        &mut self,
        mem: &mut jam_recomp_rt::native_mem::NativeMem,
        ctx: &mut jam_recomp_rt::host_loop::Ctx,
        dj: &[u64],
        call_addr: u64,
    ) {
        // The native code writes the region and the context block (and the page table is ours
        // to lend mutably too), so their pointers come from `&mut` borrows (`as_mut_ptr`): a
        // pointer from `as_ptr` is derived from a shared borrow, and writing through it is
        // undefined behaviour in Rust's aliasing model. The djump table is only read.
        let bases = [
            ptr_u64(mem.region.as_mut_ptr()),
            ptr_u64(mem.perms.as_mut_ptr()),
            ptr_u64(dj.as_ptr()),
            ptr_u64(ctx.w.as_mut_ptr()),
        ];
        // SAFETY: `call_addr` is the entry stub of the code `install` mapped into `self.code`,
        // placed against these buffers by the proved `place`; the buffers are borrowed for the
        // call, and the context block has 22 words (word 20 is the trampoline's).
        unsafe { call(&bases, call_addr) }
    }
}

#[cfg(target_arch = "aarch64")]
impl jam_recomp_rt::psi_m::Runtime for NativeRuntime {
    fn install(&mut self, code: &[u8]) -> (u64, u64) {
        install(&mut self.code, code)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn page_len_rounds_up() {
        assert_eq!(page_len(1), Some(PAGE));
        assert_eq!(page_len(PAGE), Some(PAGE));
        assert_eq!(page_len(PAGE + 1), Some(2 * PAGE));
        assert_eq!(
            page_len(usize::MAX - (PAGE - 1)),
            Some(usize::MAX - (PAGE - 1))
        );
    }

    // Each rejection alone: zero length, then overflow of the rounding.
    #[test]
    fn page_len_rejects_zero() {
        assert_eq!(page_len(0), None);
    }

    #[test]
    fn page_len_rejects_overflow() {
        assert_eq!(page_len(usize::MAX - (PAGE - 2)), None);
        assert_eq!(page_len(usize::MAX), None);
    }

    #[test]
    fn copy_bytes_copies_exactly() {
        let src = [1u8, 2, 3, 4, 5];
        let mut dst = [0xaau8; 7];
        unsafe { copy_bytes(dst.as_mut_ptr().add(1), &src) };
        assert_eq!(dst, [0xaa, 1, 2, 3, 4, 5, 0xaa]);
        unsafe { copy_bytes(dst.as_mut_ptr(), &[]) };
        assert_eq!(dst, [0xaa, 1, 2, 3, 4, 5, 0xaa]);
    }

    #[cfg(target_arch = "aarch64")]
    #[test]
    fn exec_buf_runs_code() {
        // mov x0, #42 ; ret
        let code: [u8; 8] = [0x40, 0x05, 0x80, 0xd2, 0xc0, 0x03, 0x5f, 0xd6];
        let b = ExecBuf::new(&code).unwrap();
        let f: extern "C" fn() -> u64 = unsafe { core::mem::transmute(b.addr() as usize) };
        assert_eq!(f(), 42);
        assert!(ExecBuf::new(&[]).is_none());
    }
}
