# Recompiler group 2b: memory templates and the shared slow path

Status: **proved** (assembly level and the link to the Rust emitter; two stub-blob hypotheses pending, §4, §7). Written 2026-11-29.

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

**The frozen-form results** (lean-isa):
- `Recomp.Arm64.Mem.mem_templateOKAsm` (MemOK.lean): `TemplateOKAsmOn B MemRows (emitMem slowEntry)`
  for every backend `B`, where `MemRows ins := (accOf ins).isSome` (exactly jam-lean's 30 memory rows,
  `accOf_isSome`). Hypotheses about the stub blob only: `hslow` (the slow entries meet `SlowPathOK`)
  and `hin` (they are 4-aligned code addresses). `CallFits` is derived (`callFits_of_inCode`).
- `Recomp.Arm64.Mem.Link.mem_templateOKOn` (MemLink.lean): **`TemplateOKOn arm64Backend MemRows`** for
  the real backend (the Aeneas translation of `templates::emit` and the encoder), with `hslow`/`hin`
  for `memSlowEntry L = slowEntryAt (codeBase + stubs.mem_slow)`. Proof: `emitInstr_mem` (the bytes
  are the encodings of well-formed instructions that LNSym reads, through `lnsymOf`, as
  `emitMem memSlowEntry c`; built from `emit_acc_link` and one link lemma per template part), then
  `mem_templateOKAsm`. The near-call fact comes from the layout (`nearOK_of_inCode`).
- `Recomp.Arm64.Mem.Link.emit_slow_link`: the Rust `emit_slow` is `slowStub pF eF`, and its two exit
  branch fields satisfy `StubFacts.hP`/`hE`, given that the panic and exit stubs are in `B.cond`/`B`
  range of words 54 and 58 (hypotheses `hP`, `hE` on the stub offsets).

**What these do not prove**: anything about the stub's behaviour from states not set up as above;
timing; that LNSym's LDR/STR match hardware (trusted, recompiler-core §4). `hslow` and `hin` are
not discharged here: that needs the stub blob's layout (`emit_stubs` places `emit_slow` at
`stubs.mem_slow`, groups 2d/core) and the stub group's `PanicOK`/`ExitOK`.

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

## 7. Handoff note (2026-11-29, after the Refines link)

**Where things stand** (branch `claude/recomp-mem`; no PR yet; merge queue: after #84):
- lean-isa (kernel-only, no sorry): `memTemplateOK`, `slowPathOK_holds`, `mem_templateOKAsm` (§4);
  **`mem_templateOKOn`** (MemLink.lean): the real backend meets `TemplateOKOn arm64Backend MemRows`
  given `hslow`/`hin`; **`emit_slow_link`**: Rust `emit_slow` = `slowStub`.
- `lean/Refines/JamRecompArm64/TemplatesMem.lean`: interface lengths, plus value-level specs of the
  helpers (`chunk`, `gpr`, `size_of`, `slow_index`, `acc_w`, `off19`, `off26`, `entry_width`, `chk`,
  `imm*_offset`) that the link uses.
- near: decided from the code size, as 2c and compile.rs do (accepted by @parent). The backend's
  `ctxOf` sets `near := nearOf c.layout` (core child), so no extra lemma is needed.

**Open items, in order:**
1. Swap the local PanicOK/ExitOK (MemStub.lean) for 2d's StubSpec.lean once it merges.
2. After #84 merges: merge main (Templates.lean conflict: keep the core child's names), open the PR
   with a Claims section, message @parent.
3. Integration (not mine alone): discharge `hslow` (`slowPathOK_holds` + `StubFacts`, code from
   `emit_slow_link` and the stub blob layout) and `hin`.
