# Binary-proof spike: rustc's ARM64 output proved against the Aeneas Lean

Date: 2026-11-29. Branch `claude/binary-spike`. Brief: [HANDOFF.md](HANDOFF.md), "Binary-proof
spike moved early". Adam's plan:
1. Aeneas proves that the Rust equals jam-lean.
2. rustc's ARM64 output is proved equal to the Aeneas Lean, function by function, over LNSym.

Chained, the two steps give binary = jam-lean, with rustc, Charon and Aeneas out of the trusted base.

This spike measures step 2:
- **Phase 1:** the method, on three functions that already have Aeneas proofs. Done; see below.
- **Phase 2:** the recompiler runtime's trusted part. Waiting for the core child's files and the
  final `NativeCall′` statement.

No JAM or PVM implementation other than jam-lean was consulted.

## Result in one paragraph

**Step 2 works, kernel-only, for every input.**
- Three rustc-compiled functions are proved equal to their Aeneas translations by running LNSym's
  `stepi` from an AAPCS64 entry state.
- The functions:
  - `jam_codec::decode_le`: a loop over slice bytes, a stack frame and three panic paths;
  - `jam_pvm::alu::div_s_64`: branches, CCMP and SDIV;
  - `jam_codec::leading_ones`: a loop that LLVM unrolled into a TBNZ ladder.
- Each theorem covers all inputs, proves termination, and treats panics exactly: the machine panics
  if and only if the Aeneas function fails.
- Only `propext`, `Classical.choice` and `Quot.sound` are used.

**Phase 2: the runtime's trusted crate** (§6).
- Proved at binary level:
  - the entry trampoline (`tramp_enter`, `tramp_return`);
  - `ExecBuf`'s two computed steps, `page_len` and `copy_bytes` (E1, E2).
- Trusted, as the OS interface: four libc calls and `abort`.

**Costs.**
- About 10 Lean lines per machine instruction once the shared lemmas exist (about 300 lines,
  written once).
- About 1–3 hours per function.

**LNSym coverage of our compiled workspace is high.**
- Before this spike, 98.9% of instructions decoded, and 97.2% decoded and executed.
- The gaps were TBZ/TBNZ and CCMP, which the spike adds (fork patch below), then the
  `LDUR`/`STUR` family and `UMADDL`.

**The "NEON off" rule cannot be adopted as written.**
- `-C target-feature=-neon` is a hard error on `aarch64-unknown-linux-gnu`.
- Turning off LLVM's auto-vectorisers removes every NEON arithmetic instruction instead.

**Estimate for the whole block-import binary.**
- With today's method, roughly 6 person-months to 2 person-years, mostly mechanical.
- Most of that is automatable; see the estimate section.

## 1. Method

### Proof profile

The profile is defined once and used by everything that builds the proved code:
`lean-isa/BinarySpike/build.sh`, CI's regeneration check (`regen.sh`) and the Benchmarks workflow.
- rustc: the Aeneas-pinned nightly (`tools/aeneas-pin`: `nightly-2026-11-25` =
  `rustc 1.102.0-nightly (739adecd4 2026-11-24)`);
- target: `aarch64-unknown-linux-gnu`;
- `[profile.proof]` in Cargo.toml: opt-level 2, codegen-units 1, panic = abort, overflow checks on,
  debug assertions off;
- `tools/proof-rustflags`, for the flags a Cargo profile cannot hold: `-C no-vectorize-loops
  -C no-vectorize-slp -Zcross-crate-inline-threshold=never`. The two no-vectorise flags were adopted
  after the measurements in §4 (Adam, 2026-11-29); the three functions' code is byte-identical with
  and without them.

**Proved words = shipped code.** CI rebuilds every proved function under this profile. It
regenerates `lean-isa/BinarySpike/Code/*.lean` from each file's own header (symbol, object, byte
limit) and fails on any difference. It also checks the trampoline's `EXIT_OFFSET` against the
`adr x24` in the assembled object. The headers record symbols without Rust's crate-hash
disambiguator, which depends on the build path, not on the code.

The flags and the rustc version are written next to the objects.

**Finding (inlining).** Without `-Zcross-crate-inline-threshold=never`, rustc emits **no code** in
the rlib for small `pub fn`s such as `leading_ones` and `decode_le`. It marks them cross-crate
inlinable instead. With LTO (`lto = "fat"`, in the planned proof profile) such functions are
inlined into their callers. So there is no per-function proof boundary unless either:
- proved functions carry `#[inline(never)]`, or
- the caller's proof absorbs the inlined body.

Adopted (Adam, 2026-11-29): `#[inline(never)]` is mandatory on every proved function
(`docs/binary-friendly.md` §4), for new code; existing crates are retrofitted later.

### Code by symbol

- `extract.py` lists a function's words and relocations from the object, by symbol, with
  `llvm-objdump`.
- `gencode.py` writes `BinarySpike/Code/<Fn>.lean`, which contains:
  - the words;
  - each word's LNSym decoding as an `ArmInst` (`i_<off>`);
  - a decode lemma per word (`decode_raw_inst w = some i_<off>`, by `decide`).

### Theorem shape (approved by @parent)

`BinarySpike/Basic.lean`:

- **Entry precondition.**
  - The pc is at the function's words (`WordsAt s e words`), with no LNSym error.
  - `e` is arbitrary, so the theorem holds at any load address.
  - The arguments sit in `x0`… as AAPCS64 places them. A `u8` argument assumes only the low byte of
    `x0`. A `usize` is related through `toNat`, a `u64` through `.bv`, a slice as pointer + length
    with its bytes in memory.
- **`Reaches s P`**: some number of LNSym steps reach a state satisfying `P`.
- **`Outcome s₀ frame e panics res r`** relates the reached state to the Aeneas result `r`:
  - `r = ok v` gives an AAPCS64 return (`Returns`) with the result in `x0` (`res`).
    `Returns` means:
    - the pc is the entry `x30`;
    - `sp`, `x19`–`x29` and the code are unchanged;
    - memory is unchanged outside the frame `[sp₀ − frame, sp₀)`.
  - `r = fail _` means the run sits at the first instruction of one of the function's panic blocks
    (`Panics`). Under `panic = "abort"` every panic block calls a `core::panicking` function that
    aborts, so panic sites are not distinguished.
  - Requiring `ok` or `fail` also proves that `r` is not `div`, and that the machine run
    terminates.

Not claimed, in any theorem:
- the caller-saved registers `x1`–`x18` and the flags after the call;
- the panic handler's behaviour;
- the link-time targets of the panic blocks' relocated `bl`. Those blocks are not executed: the run
  stops at their first instruction. `extract.py` prints their relocations, e.g.
  `R_AARCH64_CALL26 …panic_const_mul_overflow`.

### Proof technique

1. **One semantics lemma per instruction**: `exec_inst i_<off> s = <chain of w writes>`. Each is
   proved by `simp [exec_inst, state_simp_rules]` on LNSym's definitions, with a hypothesis where
   LNSym checks something (`stp`/`ldp` need a 16-byte aligned `sp`).
2. **Symbolic execution** with `stepi_at` (fetch, decode lemma, execute) and the state normalised
   by `r_of_w` simp lemmas, through a small `xstep` macro.
3. **Branches**: case-split on the Aeneas condition, show the machine flag matches, follow both
   paths.
4. **Loops**: a loop-head invariant relating registers to the Aeneas loop state (`Inv` in
   `DecodeLe.lean`), proved by induction on the remaining count. Each machine iteration matches one
   unfolding of Aeneas's `partial_fixpoint` loop.
5. **Frames**: the prologue's `stp x29, x30` writes 16 bytes below `sp`. The epilogue's `ldp` reads
   them back (`read_mem_bytes_write_mem_bytes_16`), and every other byte is unchanged (`FI`, a frame
   invariant).

## 2. Results

All files are in `lean-isa/BinarySpike/`. Line counts include comments.

| Function | Instrs | Theorem | Lean lines | Wall time | Notes |
|---|---|---|---|---|---|
| `jam_codec::decode_le` | 22 (+ 10 in 3 panic blocks, not executed) | `DecodeLe.decode_le_binary` | 701 (about 300 of it shared lemmas, now reusable) | about 3 h, including the tooling | slice in memory, stack frame, loop, 3 panics |
| `jam_pvm::alu::div_s_64` | 10 | `DivS64.div_s_64_binary` | 262 | about 1 h | CCMP, SDIV; never fails |
| `jam_codec::leading_ones` | 26 | `LeadingOnes.leading_ones_binary` | 271 | about 1.5 h | loop unrolled into 7 TBNZ rungs; `u8` argument |

Elaboration times: about 11 s, 4 s and 8 s. The generated `Code/*.lean` files total 738 lines and
build in about 3 s.

### `decode_le_binary` in words

From any AAPCS64 entry state for `decode_le(bs, pos, n)`, LNSym's run of the compiled code reaches one
of two states:
- an AAPCS64 return with `x0 = v`, when the Aeneas `decode_le bs pos n` returns `ok v`;
- one of the three panic blocks (mul overflow, add overflow, bounds), when it fails.

This holds for **every** `bs`, `pos`, `n`.

Hypotheses:
- the code is at `e`, and `sp` is 16-byte aligned. LNSym faults on a misaligned `sp` in `stp`/`ldp`,
  and AAPCS64 requires the alignment anyway;
- `x1`, `x2`, `x3` hold the length, `pos` and `n`;
- slice byte `j` is in memory at `x0 + j`;
- slice byte `j` is not in the 16 bytes below `sp`. The code pushes its frame before reading the
  slice.

No pointer no-wrap hypothesis is needed: addresses are taken mod 2^64 on both sides.

**No `usize`-width hypothesis.** Aeneas's `usize` width (`System.Platform.numBits`) is opaque.
On a 32-bit `usize`, the Aeneas `pos + i` overflow corresponds in the 64-bit binary to an
out-of-bounds index. Both panic, so the theorem holds either way.

### `div_s_64_binary` and `leading_ones_binary`

- `div_s_64_binary`: for all `a`, `b`, a leaf return with `x0 = v.bv`, where
  `alu.div_s_64 a b = ok v`.
  - It covers the `b = 0` path, the `INT64_MIN / −1` path (CMN + CCMP + B.EQ) and the SDIV path.
  - Aeneas's `I64` division is `BitVec.sdiv`, so the proof never touches jam-lean.
- `leading_ones_binary`: for all `b : u8`, assuming only `x0`'s low byte, `x0.toNat = v.val`
  where `leading_ones b = ok v`.
  - The proof follows the unrolled ladder rung by rung against Aeneas's loop
    (`loop_rung`, `loop_eight`).

These two use the TBZ/TBNZ and CCMP semantics added in ascrivener/LNSym#9 (§3); they landed with
the pin bump to the fork's `ff24e6a`.

### Axioms

A full `lake build` of `lean-isa` passes, and so does `AxiomCheck.lean`, which covers
`BinarySpike/`: 1770 theorems at LNSym `ff24e6a`, only the three axioms. No `bv_decide`,
`native_decide` or `bv_check` is used.

### What helped

- **LNSym's `state_simp_rules`.** One `simp` call computes almost every instruction's effect on a
  symbolic state.
- **The fork's `PVMLemmas`.** It already provided byte-level memory lemmas and the CMP flag lemmas.
- **Generated code files.** Decode lemmas by `decide` are free.
- **No search-heavy automation was needed.** `omega` closes most arithmetic side goals.

### Gotchas, for the next person

- **Memory blow-up.** `simp [BitVec.toNat_add, BitVec.toNat_sub]` on
  `v + 18446744073709551600#64 = v - 16#64` (how LNSym encodes `sp − 16`) exhausted the container's
  15 GB of RAM. `rw [BitVec.sub_eq_add_neg]; congr 1` proves it instantly. Avoid `simp` on `toNat`
  of 64-bit literals.
- **`bind_tc_ok` sometimes does not fire** on Aeneas `do` blocks (`Result` is now an interaction
  tree). `simp only [bind_tc_eq, bind_ok]` does.
- **`getLsbD` vs `getElem`.** LNSym's TBNZ semantics simp to `x[k]`, while bit lemmas are stated
  with `getLsbD`. Normalise with `← BitVec.getLsbD_eq_getElem`.
- **Hygiene in tactic macros.** The local step macro refers to the local hypotheses `hc`/`hcode`, so
  it is declared with `set_option hygiene false`.
- **Build the whole fork when changing LNSym.** LNSym#9's CI found two things a build of only the
  modules `lean-isa` imports missed: the copyright-header check, and an exhaustive match on
  `BranchInst` in `Arm/Cfg/Cfg.lean` that needed the new constructor (fixed by @parent, e200a74).
  Build the fork's full default target before sending a patch.
- **Forbidden-word grep.** CI greps our Lean sources for the forbidden tactic names as whole words,
  comments included. Don't name them in comments.
- **Simp scope.** Run `simp [exec_inst, …]` only on the machine state (`conv => enter [1]`), so it
  does not rewrite the Aeneas side.

## 3. LNSym gaps

`coverage.py` decodes every instruction word of the compiled objects with LNSym's
`decode_raw_inst`. It also executes each decoded word once on an all-zero state, to flag
unimplemented variants. That execution check is approximate, since a value-dependent error can be
missed or over-reported.

The workspace measured: `jam-codec`, `jam-pvm`, `jam-trie`, `jam-collections`, `jam-recomp-arm64`
and `jam-shuffle`. The last contributes no code: it is all generic, instantiated in callers. In
total, 327 functions and 18,207 instructions; median function 12 instructions, 90th percentile 152,
largest 1,475.

| | Pinned LNSym | With the spike's patch |
|---|---|---|
| Not decoded | 193 (1.1%): TBNZ 98, TBZ 56, CCMP 37, 2 NEON | 2 (2 NEON) |
| Decoded, but exec errors | 309 (1.7%) | 309 (1.7%) |

The exec errors are:
- `LDUR`/`STUR`/`LDURB`/`STURH`/`LDURH`/`STURB`, the GPR unscaled-immediate loads and stores: 242;
- `UMADDL`: 28;
- `STR` (one form): 6;
- NEON: `USHL` 19, `USHLL` 6, `UQSUB` 4, `CMHS` 2, `UZP1`, `XTN`.

**Added by this spike** (with @parent's OK): TBZ/TBNZ and CCMN/CCMP, as ascrivener/LNSym#9
(branch `tbz-ccmp` off the fork's main). It contains:
- decode and exec, following the Arm ARM pseudocode;
- kernel-only step lemmas (`PVMLemmas/TestCompare.lean`);
- CCMP/CCMN in `DPR.rand`, so both the sail-arm differential test and the hardware co-simulation
  cover it;
- TBZ/TBNZ in `PVMDiff.randBranch`, the sail-arm diff. It is not in the hardware co-sim: that
  harness runs one instruction in line and compares registers only, so a taken branch would skip its
  epilogue.

LNSym#9 merged (`ff24e6a`) with all checks green, including the hardware co-simulation of
CCMP/CCMN on Linux and macOS; the sail-arm differential test on main, whose generators now draw TBZ/TBNZ and CCMP/CCMN, passed
(run 46297460143, 2026-11-29).

**Next gaps** (not touched; adding them needs @parent's OK):
1. the `LDUR`/`STUR` family, about 1.3% of instructions, used for stack spills and struct fields;
2. `UMADDL`;
3. the NEON integer operations above; these disappear under the adopted no-vectorise flags.

Decision (Adam, 2026-11-29): add (1) and (2) only when a proof target needs them; whole-binary
coverage comes later.

With (1) and (2), every non-NEON instruction in the workspace would decode and execute.

## 4. The costly rules (`binary-friendly.md`), measured

### NEON off

- `-C target-feature=-neon,-fp-armv8` is rejected on `aarch64-unknown-linux-gnu`:
  *"target feature `neon` must be enabled to ensure that the ABI of the current target can be
  implemented correctly"*, a hard error.
- The soft-float target `aarch64-unknown-none-softfloat` is `no_std` only, so it is tied to the
  `no_std` rule below.

The measurable alternative is `-C no-vectorize-loops -C no-vectorize-slp`, which turns off LLVM's
auto-vectorisers. Instructions that use SIMD registers:

| | Default | No auto-vectorisation |
|---|---|---|
| All instructions | 18,207 | 18,096 |
| Instructions using SIMD registers | 739 | 394 |
| of which NEON data processing (`ushl`, `and`/`add`/`orr` on vectors, `dup`, `movi`, `fmov`, `ushll`, `uqsub`, `ext`, `cmhs`, `xtn`, `uzp1`) | about 100 | 2 (`movi`, zeroing) |
| of which 128-bit loads/stores (`ldp`/`stp`/`ldr`/`str`/`ldur`/`stur` of `q` registers: inlined copies) | about 640 | 392 |

The remaining SIMD-register instructions are 16- and 32-byte block copies and zeroing. LNSym
already models the `q`-register loads and stores, so they are cheap to prove: they are moves.

**Adopted (Adam, 2026-11-29):** `-C no-vectorize-loops -C no-vectorize-slp` in the proof profile
(`docs/binary-friendly.md` §1). It removes every NEON data-processing instruction and every NEON
coverage gap. NEON stays enabled in the target (it cannot be turned off).

### `no_std` + own allocator

- **Not measurable on per-crate objects.** `std` code (Vec growth, the allocator, `memcpy`) lives
  in the standard library, not in our objects. It appears only in the linked binary.
- **Deferred** (Adam, 2026-11-29) until the first whole-binary measurement (estimate step 1
  below).
- **What can be said already.** Our objects call into `alloc::raw_vec` (reserve/grow),
  `core::panicking`, and `memcpy`/`memset`; 136 of the 327 functions contain a `bl`. Those
  callees would have to be proved once, or replaced, under any plan.

### Own `sort` / `binary_search`

Not exercised by the spike's functions. No new evidence; keep it deferred.

### Also measured: LTO changes the proof target

Proofs on per-crate objects do not carry over to an LTO-linked binary, whose code differs
(inlining, different register allocation). The proof target must therefore be **the final linked
executable**, with functions extracted by symbol from it. The tooling does not change: `extract.py`
works on any ELF. `#[inline(never)]` keeps the proved functions as symbols.

## 5. Estimate for the whole block-import binary

**Measured rate.**
- About 10 lines and roughly 5–10 minutes of agent time per instruction, for code with branches,
  memory and loops.
- Plus a one-off invariant per loop.
- Straight-line ALU code is cheaper, at about 4 lines per instruction.

**Size.**
- The proved crates compiled here have about 18k instructions.
- A block-import binary adds the state-transition crates, crypto (already planned to be proved),
  `alloc`/`core` pieces and the runtime. Guess: 50–100k instructions in about 1,500–3,000
  functions.

**With today's method.**
- 500k–1M Lean lines.
- About 6 person-months to 2 person-years of agent effort, at the pace of this spike.
- The largest functions (`compile` and the PVM interpreter loop, over 1,000 instructions) would need
  splitting with `#[inline(never)]` helpers first.

**What would cut this 5–10×.**
1. **Generate the per-instruction semantics lemmas** automatically from `gencode.py`'s decodings.
   They are all one `simp` call: no human input.
2. **A symbolic-execution tactic** that runs straight-line segments and branches to completion and
   leaves only the Aeneas side goals and loop invariants. The current `xstep` macro is a crude first
   version of this.
3. **Proof structure that mirrors Aeneas's.** One machine loop per Aeneas loop function, and
   invariants that restate Aeneas's own loop specs from `Refines/`.
4. **Close the LNSym gaps above** before scaling.

With these, the bulk becomes mechanical and the human or agent effort concentrates on loop
invariants and calls between functions. A realistic target is 2–4 months for the full binary,
after about 1 month building the automation.

**Recommended next steps.**
1. Build and link a first proof-profile block-import executable, with LTO, `#[inline(never)]` on
   Aeneas-proved functions and the no-vectorise flags.
2. Re-run `coverage.py` on that executable, not on per-crate objects.
3. Then decide the `no_std`/allocator question on real numbers.

## 6. Phase 2: the runtime's trusted part

Target (Adam, via @parent): the trampoline, `ExecBuf`, the call and the pointer conversions, proved
against the call clause `NativeCall′`, with libc's calls trusted as the OS interface.

**The crate** (`crates/jam-recomp-native`, `no_std`, AArch64 only; one dependency, `libc` 0.2.190):

| Item | Status |
|---|---|
| `jam_trampoline` (22 instructions, `global_asm!`) | proved: `BinarySpike.Trampoline.tramp_enter`, `tramp_return` |
| `call(bases, call_addr)`, `exit_addr()` = trampoline + 52, `ptr_u64` | trusted (one call, an address computation, a cast) |
| `page_len(n)`: `None` for `0` or on overflow, else `n` rounded up to 4 KiB | proved: `BinarySpike.ExecBuf.page_len_binary` (E1) |
| `copy_bytes(dst, src)`: a byte loop with volatile stores (no `memcpy`) | proved: `BinarySpike.ExecBuf.copy_bytes_binary` (E2) |
| `ExecBuf::new` = `page_len`, `mmap` RW, `copy_bytes`, `mprotect` RX, `__clear_cache`; `Drop` = `munmap` | the libc calls trusted (README, trusted base) |
| `install(slot, code) -> (code base, exit)`: aborts if `ExecBuf::new` returns `None` (decision D-a) | trusted (`abort` is a process-level failure, never a wrong result) |

**The trampoline.** It saves x19–x30 in a 96-byte frame and loads X20–X23 from the bases array
`[region, page table, djump table, context]`. It sets X24 = its return label, stores the frame's
address in **context word 20**, and branches to the entry stub. At the return label it reloads `sp`
from context word 20, restores the registers and returns. It assumes nothing about `sp` at
exitAddr, because the core does not prove `sp` preserved. Context word 20 is outside what native
code may write. `BinarySpike.Trampoline.ctx_slot_not_writable` checks it against
`RecompilerCore.ctxWords` = 20 (`Layout.Writable`, lean/Recomp/Core/Relation.lean), so widening
`Writable` breaks the build. No proved Rust writes context words ≥ 20: the host loop writes words
0–18 only (`host_loop.rs`, constant indices), and words 20–21 belong to the trusted crate (`Ctx`
becomes `[u64; 22]` with the core child's restated clause).

**Composition** (the argument behind the trusted clause; a Lean statement is the core child's
restated `NativeCallAt`):
1. `tramp_enter` gives a `Fixed` state at the call address. The Rust `call` derives the four bases
   from the buffers it passes, and `install` returns the code base (`ExecBuf::addr`) and exit
   (`exit_addr()`).
2. The core's `CallSimulation`/`Segment` runs the native code to the first arrival at exitAddr,
   leaving every byte outside `L.Writable` unchanged and X23 = the context base (`Fixed`).
3. Then `tramp_return` applies: context word 20 is outside `Writable`, and so is the frame, given one
   OS fact: at each native call, the trampoline's 96-byte stack frame is disjoint from the Writable region (the PVM region and ctx words 0–19); an OS non-overlap fact, trusted. Used where `tramp_return` composes with `NativeCallAt`.

**`ExecBuf`.** Two statements are proved. E1 (`page_len_binary`, 6 instructions, no loop) returns
rustc's two-register `Option<usize>`: tag in `x0`, payload in `x1`. E2 (`copy_bytes_binary`,
7 instructions, one loop) is proved by induction on the bytes left, with an invariant at the loop
head (`Inv`): bytes `dst + k` for `k < i` copied, every other byte as at entry. Its disjointness
hypothesis is `mmap`'s freshness. The code buffer is never written after `mprotect`. That is what
makes LNSym's fixed program map, separate from data memory, a faithful model of the installed code.

**Cost.** Trampoline 475 lines, E1 and E2 together 434 lines of Lean. Each proof uses the
Phase-1 method unchanged (one semantics lemma per instruction, `stepi_at`, `Reaches`), with no new
LNSym instructions.

## Files

`lean-isa/BinarySpike/`:

| File | Contents |
|---|---|
| `build.sh` | builds the proved crates under the proof profile (`[profile.proof]` in Cargo.toml + `tools/proof-rustflags`) |
| `regen.sh` | rebuilds and regenerates every `Code/*.lean` from its header, and checks `EXIT_OFFSET` against the object; CI fails on any diff |
| `extract.py`, `gencode.py` | code by symbol, and the generated `Code/*.lean` |
| `coverage.py` | LNSym coverage measurement |
| `Basic.lean` | the theorem shape (`WordsAt`, `Reaches`, `Returns`, `Panics`, `Outcome`) |
| `DecodeLe.lean`, `DivS64.lean`, `LeadingOnes.lean` | the Phase-1 proofs |
| `Trampoline.lean`, `ExecBuf.lean` | Phase 2: the trusted crate's trampoline, `page_len`, `copy_bytes` |

`lean-isa/lakefile.lean` gains the `BinarySpike` library. `lean-isa/AxiomCheck.lean` checks it.
