# Recompiler group 2b: memory templates and the shared slow path

Status: **statements for review; nothing proved yet except the probe**. Written 2026-11-29.

Inputs: [recompiler-core.md](recompiler-core.md) (§2.3 `MemRel`, §2.4 the memory facts, §8 decisions),
[recompiler-scoping.md](recompiler-scoping.md) §3.7, [jam-pvm.md](jam-pvm.md) (memory, exec_mem),
`lean/Recomp/Core/*` (merged), 2a's `lean-isa/RecompArm64/{Target,Step}.lean`, LNSym fork
`pvm-recompiler` at 53f5ee3. No other JAM or PVM implementation was read.

Lean: `lean-isa/RecompArm64/Templates/Mem.lean` holds the statements (type-checked, no proofs).
`lean-isa/probe/MemProbe.lean` is the cost probe (outside the library glob; needs the LNSym bump, §6).

## 1. The native memory relation

Nothing new is defined. The templates rely on:

| Fact | Where | Used for |
|---|---|---|
| `MemRel`: byte B + a is `μ.read a` (a < 2^32); byte T + p is `permByte (μ.pages.get? p)` (p < 2^20) | core, merged | loads, stores, the permission check |
| `permByte`: 0 = ∅, 1 = R, 2 = W | core, merged; PMem's `Perm` has the same `repr(u8)` | load allowed iff the byte ≠ 0; store allowed iff it is 2 |
| `Fixed`: X20 = B, X21 = T, X23 = context block | core + 2a's `Target` | addressing |
| **`LayoutDisjoint L`** | core, merged, **but not a hypothesis of `TemplateOK`** | a store into the region keeps the page table, djump table and context block (§5, D-a) |

So the region is **flat**: PVM address a is native address B + a. The fast path does one native
`LDR`/`STR` at `[X20, X13]` with X13 = a.

## 2. The template (every one of the 30 rows)

For an access of n octets (n ∈ {1, 2, 4, 8}) at raw index A, with a = A mod 2^32:

```
  ; address: a = (φ_b + x) mod 2^32 (indirect rows) or x mod 2^32 (direct rows, Wb = WZR)
  MOVZ X14, #x[15:0] ; MOVK X14, #x[31:16], LSL #16
  ADD  W13, Wb, W14                ; X13 = a (32-bit add, zero-extended)
  ; one page, no wrap (omitted for n = 1)
  ADD  X14, X13, #(n-1)            ; 64-bit: a + n - 1 ≥ 2^32 lands on "page 2^20"
  EOR  X14, X14, X13
  CMP  X14, #1, LSL #12            ; (a ⊕ (a+n−1)) < 4096  ⇔  same page, no wrap
  B.HS slow
  ; permission
  ORR  X14, XZR, X13, LSR #12      ; page index
  LDRB W14, [X21, X14]
  CBZ  W14, slow                   ; loads (stores: CMP W14, #2 ; B.NE slow)
  ; the access
  LDR  Wa, [X20, X13]              ; LDRB/LDRH/LDR W/LDR X, LDRSB/LDRSH/LDRSW, STRB/STRH/STR W/STR X
  B    cont
slow:
  MOVZ X14, #ı[15:0] ; MOVK X14, #ı[31:16], LSL #16
  (stores: ORR X15, XZR, Xa  — or the immediate into X15 for store_imm*)
  BL   mem_slow(n, w)
  (loads: ORR Xa, XZR, X15 — signed loads: ORR Xa, XZR, X15, LSL #(64−8n) ; ADD Xa, XZR, Xa, ASR #(64−8n))
  B    cont
```

- Only shifted-register, add/sub-immediate, move-wide, compare-and-branch, B.cond, B/BL/RET and
  load/store forms. No bitfield or logical-immediate encodings (their `decode_bit_masks` would be
  expensive to reason about kernel-only).
- The fast path is 7 instructions (n = 1) or 11 (n > 1) to the access, plus the branch to `cont`.
- Scratch: X13–X15 in the template; the stub also uses X16, X17 and X30.

## 3. The slow path (shared stub, inside the stubs blob)

Entry `mem_slow + 8j` for each (n, w): `MOVZ X16, #n ; B common_w`. Then, loop-free except the
access itself:

1. Check the page of a; if it is not accessible, the exception address is a's page base.
2. Check the page of (a + n − 1) mod 2^32 (32-bit `ADD`/`SUB`, so the wrap is free); if not
   accessible, the exception address is that page's base.
3. On an exception at page base p: p < 2^16 → branch to the panic stub (φ, μ unchanged; ☇ with
   ı = 0, ϱ̃ = ⊥). Otherwise exit F(p) with ı = X14, ϱ̃ = ⊤, through 2d's exit stub.
4. Otherwise do the access octet by octet at B + ((a + k) mod 2^32), k < n (this covers page
   straddles and the 2^32 wrap), and `RET`. A load returns the zero-extended value in X15.

Why 1–2 give jam-lean's exact ε^μ (`memoryException`: the least inaccessible *raw* index, then
mod 2^32): an access of n ≤ 8 octets touches at most two pages, consecutive mod 2^32. If the
first is bad, offset 0 is the first bad one. Otherwise the first bad offset is the first octet of
the second page, which is that page's base. And q < 2^16 iff its page base < 2^16, since 2^16 is
page-aligned. This is a target-neutral Spec lemma (`lean/Spec/Recomp/Mem.lean`), proved from
`memoryException_range` and `accessible_of_page`.

## 4. Statements (in `Templates/Mem.lean`)

**`SlowPathOK L entry`** (the stub's contract; my part of `StubsOK`). From `entry n w` with
`Fixed`, `RegsRel φ`, `MemRel μ`, ϱ in X19, X13 = a < 2^32, X14 = ı < 2^32, X15 = v (stores),
X30 = ret, there is m > 0 with `Segment s m` and, by `firstBad μ w a n` (the first offset whose
address mod 2^32 is inaccessible):
- `none`: at ret; `Fixed`, `RegsRel φ`, X19–X28 unchanged; a store leaves `MemRel` of
  `μ.writeN a (ℰ_n v)`; a load leaves `MemRel μ` and X15 = ℰ⁻¹(μ[a..a+n)).
- `some k`: `AtExit` of `excResult i ϱ φ μ ((a + k) mod 2^32)`: ☇ with ı = 0, ϱ̃ = ⊥ below 2^16;
  else F(page base) with ı = i, ϱ̃ = ⊤; φ, μ, ϱ as before the step.

**`MemTemplateOK B slowEntry Rows emit`** (per row). Exactly the frozen `TemplateOK` (as 2a's
`TemplateOKAsmOn`: code as decoded instructions; `hexit` is what `CodeHas` + `ExitOutsideCode`
give), restricted to `Rows`, with two added hypotheses: `LayoutDisjoint L` and
`SlowPathOK L (slowEntry L)`. The conclusion is the core's `InstrPost`, unchanged.

The first two rows: `load_ind_u32 a b x` and `store_u16 a x`. For `load_ind_u32`, with A = φ_b + x
and q = A mod 2^32, `InstrPost` reads (via `Spec.Pvm.exec_loadIndU32`, `memoryException_range`,
`finalState_*`): all of q … q+3 (mod 2^32) readable → at `entryL (next i)` with φ_a := ℰ⁻¹₄(μ[A..A+4)),
ϱ and μ unchanged; else `AtExit (excResult i ϱ φ μ ((q + k) mod 2^32))` for the first unreadable k.

**What these do not prove**: anything about the stub's behaviour from states not set up as above;
timing; that LNSym's LDR/STR match hardware (trusted, recompiler-core §4).

## 5. Discrepancies and requests (for @parent)

- **D-a. `TemplateOK` lacks `LayoutDisjoint L`.** A store at B + a must not change the page table
  (needed for `MemRel` afterwards), the djump table (`Fixed`) or the context block. The same holds
  for every exit stub, which writes the context block and then needs `MemRel` of the region.
  `LayoutSpec` doesn't give it either; `BasesOK` (the compiler child's) does. Proposed fix: add
  `LayoutDisjoint L` to `LayoutSpec` and as a hypothesis of `TemplateOK`, `ChargeTemplateOK` and both
  halves of `StubsOK`. The core passes it through; the compiler gets it from `BasesOK`. No top-level
  statement changes. **Recommended.**
- **D-b. PMem's octet store is two-level; `MemRel` needs a flat region.** The native module reads and
  writes B + a directly. The runtime should reserve a flat 4 GiB region (zero-filled lazily by the
  OS) for the octets and a 2^20-byte table for the permissions (PMem's `perms` layout and encoding
  already match `permByte`). PMem stays the interpreter's memory; the native host accessors work on
  the flat region. **Recommended**; it is the page-memory and runtime children's design call.
- **D-c. Where the slow path is emitted.** It is in the stubs blob, which 2d's `misc::emit_stubs`
  produces. Proposed interface: `mem::slow_len()` and `mem::emit_slow(near)`, spliced by
  `emit_stubs` at `stubs.mem_slow`; entry for (n, w) at `mem_slow + 8·j`. Needs the compiler child's
  and 2d's agreement.
- **D-d. Contracts I need from 2d.** (1) The panic stub from *any* state with `Fixed`, `RegsRel φ`,
  `MemRel μ`, ϱ in X19 (not only when entered as some index's entry), reaching
  `AtExit ⟨☇, 0, ϱ, ⊥, φ, μ⟩`. (2) A common exit taking kind/payload/ı/ϱ̃ in X13/X14/X15/X16 and
  reaching `AtExit` of that result with φ from X0–X12 and ϱ from X19. If 2d prefers other registers,
  I adapt.
- **D-e. LNSym pin.** Register-offset LDR/STR, LDRH/STRH and LDRSB/LDRSH/LDRSW are in the fork from
  ff95be4; 2a's `lean-isa` pins 8145a38. Bumping to 53f5ee3 (the branch head) rebuilds in 55 s and
  2a's proofs still build (checked locally). 2a owns the lakefile.
- **D-f. Long `BL`** (code over 1 MiB / 128 MiB): `ADR X30, ret ; movConst X16 ; BR X16` (fork has
  `BR`). To align with the encoder and 2a's `gotoFrom`.
- **D-g. PVMLemmas.** The byte-level lemmas below are LNSym-generic; they belong in the fork's
  `PVMLemmas`, coordinated with the LNSym child.

## 6. Cost of kernel-only memory reasoning in LNSym (measured)

Probe: `lean-isa/probe/MemProbe.lean`, against LNSym 53f5ee3, Lean v4.36.0, 4 cores. All
theorems: axioms `propext`, `Classical.choice`, `Quot.sound` only. No `bv_decide`, `bv_check`,
`native_decide` or `simp_mem`.

| Lemma | What | Lines | Time |
|---|---|---|---|
| `read_mem_write_mem_bytes_ne` | a byte outside an n-byte write is unchanged (replaces `Memory.read_write_bytes_different`) | 10 | < 0.1 s |
| `read_mem_write_mem_bytes_eq` | byte k of an n-byte write | 20 | 0.1 s |
| `memRel_load` | n bytes at B + a (a + n ≤ 2^32) are ℰ⁻¹(μ.readN a n) | 13 | < 0.1 s |
| `memRel_write`, `memRel_store` | an n-byte store keeps `MemRel` with `μ.writeN a (ℰ_n v)` (uses `LayoutDisjoint`) | 22 + 30 | 0.1 s |
| `exec_ldrW`, `exec_strW` (unsigned offset) | one LNSym step of the instruction | 9 each | 0.3–0.5 s |
| `exec_ldrW_reg`, `exec_strh_reg`, `exec_ldrsh_reg` (register offset) | the same, fork forms | 9–12 each | 0.7 s each |

Whole file: 13 theorems, ~190 lines, 3.2 s wall (simp 3.8 s CPU, kernel type checking 0.4 s).

**Reading.** Kernel-only memory reasoning is cheap at this level. LNSym's general separation
automation is not needed: the templates touch only fixed regions (the region, the page table, the
context block), and `omega` handles their address arithmetic directly. Frictions: LNSym's
dependent-width `if` in the signed loads needs a `generalize`; the `option` field of the
register-offset class needs the anonymous constructor. The cost will be in composing the
template's control flow (two branches, a call and a return) and the slow path's byte loop, not in
bit-vectors. Estimate (judgement): a generic fast-path lemma ~250 lines, then ~30 lines per row;
the slow path ~500–800 lines; under 10 s of checking per template.

## 7. Handoff note (2026-11-29, before compaction)

**Where things stand** (branch `claude/recomp-mem`, built on 2a's `claude/recomp-alu`; no PR yet):
- Lean (lean-isa, kernel-only, no sorry): `memTemplateOK` (MemTemplate.lean) and `slowPathOK_holds`
  (MemStub.lean) are proved. The far call is the position-independent far jump (`farJump` in Mem.lean =
  the encoder's `jump_far`), preceded by `ADR X30, #32`. lean-isa AxiomCheck: 668 theorems.
- `SlowPathOK` is stated with `accessExc` (jam-lean's ε^μ for the access). This is equivalent to the
  approved firstBad/excResult form by `Spec.Pvm.memoryException_range`.
- Rust `crates/jam-recomp-arm64/src/templates/mem.rs` mirrors `memCode`/`slowStub`. `emit` calls
  `emit_acc`, which is built from part functions (`val_code`, `addr_code`, `check_code`, `perm_code`,
  `access_code`, `slow_head`, `call`, `fix_code`) so the proofs stay fast. Tests: lengths for all 30
  rows, near and far; LLVM disassembly of two templates and the slow path.
- `lean/Refines/JamRecompArm64/TemplatesMem.lean` proves the interface lengths for the real code. These
  feed the `mem` section of `Templates.lean` (moved below the stub section). `lean/Recomp.lean` imports
  `Spec.Recomp.Mem`. lean/ AxiomCheck: 2792 theorems.

**Decisions** (parent): D-a LayoutDisjoint; D-b flat 4 GiB region + perm table; D-c slow path at
`4·misc::stubs_len()`, entries 8 bytes apart; D-d own exits, PanicOK/ExitOK agreed with 2c (X13 kind,
X14 payload, X15 ı); D-f far jump; D-g byte lemmas go to PVMLemmas; option (a): `i < 2^32` is a
TemplateOK hypothesis (#76).

**Open items, in order:**
1. Merge main once 2a has rebased. As of today `Target.lean:247` breaks against #76. Bring in:
   - #76: InCode, plus `i < 2^32` in TemplateOK. Drop my own `i < 2^32`/`CallFits` and derive CallFits from InCode.
   - #78: `jump_far`.
   - #79: PVMLemmas. Delete `Templates/MemBytes.lean` copies.
   - #80: `Fixed` now has `gpr X24 = exitAddr`; templates and the slow path must not write X24 (they
     don't: scratch is X13–X17, X30). Extend `fixed_frame`/`KeepS` uses accordingly.
2. Ask @parent how near is decided: Lean `emitMem` uses `code.length ≤ 2^20`, Rust uses `cx.near`.
   My recommendation is to parametrize emitMem by `near`.
3. Refines link: Rust `emit_acc`/`emit_slow` under `lnsymOf` equals `memCode`/`slowStub`.
4. Swap local PanicOK/ExitOK (MemStub.lean) for the shared file once it merges. 2d
   (`claude/recomp-misc`) publishes it; 2c has a copy in `Stubs.lean` on `claude/recomp-control-v2`
   (namespace `Recomp.Arm64.Control`).
5. Instantiate `StubFacts`/`CallFits` from layout lemmas.
6. Docs/README "what's proved" rows; PR with Claims section; message @parent.

**Next step:** item 1 once 2a's rebase lands (check `git merge-base --is-ancestor origin/main
origin/claude/recomp-alu`); otherwise item 3.
