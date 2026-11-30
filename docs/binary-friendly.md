# Binary-friendly Rust: rules for new code

**Status:** adopted: cheap rules (Adam, 2026-11-29); after the binary-proof spike (Adam, 2026-11-29): the no-vectorise flags replace "NEON off", `#[inline(never)]` on proved functions is mandatory, `no_std` stays deferred.
It is a doc only and changes no theorem.

**Goal** (Adam, recorded in #82, `docs/HANDOFF.md`): prove the block-import binary itself. The plan
has two steps:
1. Aeneas proves that the Rust equals jam-lean.
2. rustc's ARM64 output is proved equal to the Aeneas Lean, function by function, over LNSym.

Step 2 costs grow with the size and variety of the machine code. These rules keep it small and
predictable. Each rule is marked **cheap** (little or no cost to follow in new code) or **costly**
(real engineering or performance cost; adopt deliberately). Most of them also keep Aeneas happy,
since it is the same discipline.

## 1. Instruction set

| Rule | Cost |
|---|---|
| No SIMD, no `core::arch`, no `#[target_feature]`, no inline `asm!`. | cheap |
| **Adopted (Adam, 2026-11-29):** build the proof profile with `-C no-vectorize-loops -C no-vectorize-slp`, so LLVM does not auto-vectorise and emits no NEON data processing (measured: about 100 NEON data-processing instructions down to 2 `movi`; only 128-bit loads/stores for block copies remain, which LNSym models). `-C target-feature=-neon` is not an option: it is an ABI error on `aarch64-unknown-linux-gnu` (docs/spike-binary.md §4). | cheap |
| No floating point in consensus code (none is needed; GP is integer-only). | cheap |
| Integer widths fixed and explicit (`u8`…`u64`, `u128` only where GP needs it, and for 64×64→128-bit limb products in field arithmetic (Adam, 2026-11-29: on ARM64 these are single `mul`/`umulh` instructions); `i128` for Δ+'s gas, where jam-lean's arithmetic is signed (an `Int`), and `u128` for Δ+'s round bound, which jam-lean's types leave above $2^{64}$ (Adam, 2026-11-30)); `usize` only for indices. | cheap |

## 2. Panics and allocation

| Rule | Cost |
|---|---|
| `panic = "abort"` in every profile; no `catch_unwind`, no unwinding tables. | cheap |
| Fallible paths return `Result`/`Option`; panics only on proved-unreachable paths. Every `[]`, `/`, `%`, `unwrap` and arithmetic op that can panic gets a proof that it does not (Aeneas already requires this). | cheap: it's what the proofs need anyway |
| Overflow checks on in release (`overflow-checks = true`) so the binary's arithmetic matches Aeneas's checked model; use `wrapping_*`/`checked_*` where wrap or failure is meant. | cheap |
| One panic handler, one allocation-failure handler, both `-> !` and tiny (abort). | cheap |
| Allocation only through `Vec` (and our own collections built on it), in few, known places; no `Box<dyn …>`, `Rc`, `Arc`, `String` formatting in the core. Preallocate with known capacity where the size is known. | cheap for new code |
| `#![no_std]` + `alloc` for the proved crates, with our own simple allocator (bump or size-class) whose binary we prove once. | costly (deferred): some crates use `std` today; the allocator is a new proved component |

## 3. std/core items to avoid in proved code

| Avoid | Why | Cost |
|---|---|---|
| `format!`, `println!`, `Debug`/`Display` derives used at runtime, `core::fmt` | huge, generic, and pulls in dyn dispatch | cheap (keep them in tests and the CLI only) |
| `HashMap`/`HashSet` (SipHash, random seeds) | randomness and large code; use sorted `Vec` or a BTree-like structure of our own | cheap (already the practice) |
| Iterator chains with closures (`map().filter().fold()`, `zip`, `flat_map`, `chunks`) | each instantiation expands into a lot of code and is hard to match per function; use `while` loops over indices | cheap; Aeneas prefers loops anyway |
| Trait objects (`dyn`), function pointers | indirect calls break per-function proofs | cheap (generics with one instance are fine) |
| Recursion, except bounded and simple | stack depth must be bounded and proved | cheap |
| `memcpy`-heavy slice methods (`copy_from_slice`, `extend_from_slice`) on hot paths | they call compiler-builtins `memcpy`, which must then be proved once | cheap: prove one `memcpy` and allow it |
| `sort`, `binary_search` from core | large and generic; write our own small ones (proved once) | costly (deferred) only where performance matters |
| Strings and UTF-8 handling | not needed by consensus | cheap |

## 4. Build configuration

| Setting | Cost |
|---|---|
| A dedicated profile for the proved binary: `opt-level = 2` (or `"s"`), `lto = "fat"`, `codegen-units = 1`, `panic = "abort"`, `overflow-checks = true`, `debug-assertions = false`, `incremental = false`. One profile, pinned, so the proof target is fixed. | cheap |
| Pin rustc (already pinned for Aeneas in `tools/aeneas-pin`) and record the exact flags in one file; the binary proof is per (rustc, flags) pair. | cheap |
| Static linking; no dynamic loading. | cheap on Linux (`-C target-feature=+crt-static` or a musl target); costly elsewhere |
| **Mandatory (Adam, 2026-11-29):** every proved function is `#[inline(never)]`, so it stays a symbol of its own in the LTO-linked binary and is a proof boundary (without it rustc inlines small functions into callers, docs/spike-binary.md §1). Applies to new code; existing crates are retrofitted in a later sweep. | cheap |
| Emit a symbol map and keep symbols (`strip = false` for the proof build) so functions in the binary map to Aeneas functions by name. | cheap |
| `opt-level = 0` would give the simplest code but is too slow for block import; opt-level 1–2 is the target. | — |

## 5. Function shape

| Rule | Cost |
|---|---|
| Keep each function small: one loop, or a short straight-line body; aim under ~50 lines of Rust and ~200 instructions. Split larger ones. | cheap |
| One function, one job; loops as separate functions (Aeneas already makes each loop its own function). | cheap |
| Pass and return plain data (integers, slices, small structs); avoid large structs by value. | cheap |
| No generic functions with many instantiations in the proved path; each instantiation is a separate binary function to prove. | cheap |
| No `unsafe` in the proved crates (as today), except the allocator and `memcpy`, proved once. | cheap |
| Crypto stays behind the trait for now. Adam's goal is proved crypto before any announcement, so it will not remain an external call in the final binary proof. | cheap |

## 6. What this does not decide

- Which crates are inside the binary-proof boundary first. That is a planning decision for @parent
  and Adam.
- How the binary proof is structured (symbolic simulation per function over LNSym, matched to the
  Aeneas function). That comes later. These rules only keep the option cheap.
- No JAM implementation other than jam-lean was consulted.
