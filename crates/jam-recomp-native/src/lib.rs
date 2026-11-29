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

#![no_std]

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

/// `n` rounded up to a whole number of pages, or `None` if that overflows. Proved at binary level
/// (`BinarySpike.ExecBuf.page_len_binary`).
#[inline(never)]
pub fn page_len(n: usize) -> Option<usize> {
    match n.checked_add(PAGE - 1) {
        Some(m) => Some(m / PAGE * PAGE),
        None => None,
    }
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
