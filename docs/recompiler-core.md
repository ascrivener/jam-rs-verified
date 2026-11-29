# Recompiler core: target-neutral statements

Status: **statements and design, reviewed** (decisions recorded in §8). Nothing here is proved. Written 2026-11-29.

The Lean sketches are in [`lean/Spike/RecompilerCore/`](../lean/Spike/RecompilerCore). It is a
standalone lake project outside `lean/`'s build and AxiomCheck. It type-checks against jam-lean at
the pinned commit (`lake build`, 119 jobs, no warnings in our files). Every theorem there is a
`def … : Prop`; there is no `sorry`, `axiom` or `theorem`.

Inputs: [recompiler-scoping.md](recompiler-scoping.md) (§3.9 sketched `compile_correct`),
[spike-arm64.md](spike-arm64.md), [spike-rv64.md](spike-rv64.md), [jam-pvm.md](jam-pvm.md), and
jam-lean's `PVM/Machine.lean`, `Invocation.lean`, `Memory.lean`, `Exec.lean` and `Logic/Free.lean`.
No other JAM or PVM implementation was read.

Adam's decisions this builds on (2026-11-29):
- ARM64 first, with LNSym as the proof model.
- The recompiler is Rust proved via Aeneas, as a verified compiler (correct for every program).
- Kernel-only tactics: no `bv_decide`.
- Explicit bounds checks in emitted code, not guard pages.

---

## 1. Summary

**The theorem, in one sentence.** For every blob `p`, the module `compile p` is placed at bases
the runtime's checked constructor accepts, and installed in a machine state that represents
(ı, ϱ, ϱ̃, φ, μ). The ISA model run from that state then reaches the module's return address,
writing only the PVM region and the context block on the way. At the **first** arrival there, the
state represents jam-lean's `PVM.psi p ı ϱ ϱ̃ φ μ`, exactly: status, ı, ϱ, ϱ̃ and φ are equal, and
μ is equal as GP's $\mathbb{M}$ sees it.

**How the proof splits:**

| Layer | Statement | Who proves it | Knows about |
|---|---|---|---|
| Core | `core_simulation`: per-index obligations ⇒ the simulation | core child, once | jam-lean (through `Spec`), the abstract `Isa` |
| Glue | `core_obligations_of_backend`: `LayoutSpec` + per-target obligations ⇒ per-index obligations | core child, once | the abstract `Backend` |
| Per target | `TemplateOK`, `ChargeTemplateOK`, `StubsOK` for ARM64 | template children | LNSym, the assembly-level templates |
| Encoder | LNSym's decoder inverts the Rust encoder on every emitted instruction | encoder child | LNSym's decoder, Aeneas |
| Compiler | `LayoutSpec` for `compile p`, and `compile_total` | compiler child | Aeneas, `Refines.JamPvm.*` |
| Runtime | `psiH_native_correct` (the host loop); the `place` constructor; witnesses | runtime child | Aeneas, the page-table memory |

**Design points that differ from, or sharpen, the scoping report:**
- **Two entries per instruction start**, `entryL i` (ϱ̃ = ⊤) and `entryC i` (ϱ̃ = ⊥), for every
  valid ı, not only for block starts. Ψ may be entered at any ı with either flag, and the OOG exit
  must report that ı. ϱ̃ is not stored: it is which entry the pc is at.
- **One panic stub serves every place where deblob fails.** That covers an invalid blob, an ı
  that is not an instruction start, and a terminator that falls through past the end of 𝐜. In
  each case Ψ panics with ı = 0, ϱ̃ = ⊥ and ϱ unchanged (`PVM.runFuel`).
- **The memory relation is pointwise and total.** All 2^32 bytes are represented, plus one
  permission byte per page. It needs **no invariant on μ** (no `MemInv`), and it determines μ
  up to `Equiv32`: GP's equality of RAM on $\mathbb{N}_{2^{32}}$ (§2.3, decision D1).
- **First arrival and confinement are part of every obligation** (`Segment`). The real CPU
  leaves the module at the first arrival at the return address, so the theorem must be about that
  arrival. Confinement is the sandbox property. On LNSym it is also what justifies the model's
  separate program map (§4).
- **Gas exactness is per index, not per block.** `ChargeOK` at index i is jam-lean's `chargeGas`
  with ϱ̃ = ⊥, which charges ϱ^Δ(𝔏(i)). That holds for a mid-block entry as well as a block start.

---

## 2. Interfaces

### 2.1 The abstract ISA (`RecompilerCore/Isa.lean`)

```lean
structure Isa where
  State : Type
  Reg : Type
  step : State → State                       -- LNSym: stepi; total
  pc : State → BitVec 64
  gpr : State → Reg → BitVec 64
  readByte : State → BitVec 64 → BitVec 8
  CodeAt : State → BitVec 64 → List (BitVec 8) → Prop   -- LNSym: the program map; Sail: memory

structure Target where
  isa : Isa
  regMap : Fin 13 → isa.Reg                   -- φ_k lives in regMap k
  gasReg memBaseReg permBaseReg djumpBaseReg ctxBaseReg exitReg : isa.Reg
  Cfg : isa.State → Prop                      -- LNSym: no error recorded; Sail: U-mode, bare, …
```

- `Target.WellFormed`: `regMap` is injective and avoids the reserved registers. Each target
  proves it; it is not a hypothesis of the final theorem.
- `CodeSub` is the one ISA law the glue needs: installed code contains its sub-ranges. Each
  target proves it.
- The core never unfolds an ISA model. Everything it reads goes through these fields.

### 2.2 The native module and its placement (`Layout`)

```lean
structure Layout where
  code : List (BitVec 8);  codeBase : BitVec 64
  memBase permBase ctxBase djumpBase : BitVec 64     -- B, T, context block, djump table
  djumpTable : List (BitVec 64)
  entryL entryC : Nat → BitVec 64                    -- the two entries per index
  exitAddr callAddr : BitVec 64                      -- return address; entry stub
```

- **Code.** The bytes come from the proved encoder; there is no assembler. Each valid ı has a
  template at `entryL i` and a charge sequence at `entryC i`. The stubs live at the backend's
  `stubBase`: the panic stub, the exit stubs, the memory slow path and the entry stub.
- **The PVM region** is 2^32 bytes at B; PVM address a is at B + a.
- **The page table** is 2^20 bytes at T, one byte per 4 KiB page: 0 = ∅, 1 = R, 2 = W
  (`permByte`).
- **The context block** is `ctxWords` = 20 words at `ctxBase`: kind, payload, ı, ϱ, ϱ̃, φ_0…φ_12.
- **The djump table.** Entry k is `entryC 𝐣_k` if 𝐣_k ∈ ϖ, else the panic stub.
- **Order in the code:** the stubs (including the memory slow path at `stubs.mem_slow`), then
  every valid index's template in index order, then every valid index's charge sequence, which
  ends in a branch to the template.
- **Writable addresses** are the PVM region and the context block. The code, the page table and
  the djump table are read-only to the module: Ψ never changes page modes.

### 2.3 The relations (`RecompilerCore/Relation.lean`)

| Relation | Says | Bridge-rule check |
|---|---|---|
| `RegsRel s φ` | `gpr s (regMap k) = (φ.get k).toBitVec` for all 13 k | projection; injective because `regMap` is |
| `MemRel s μ` | `readByte s (B + a) = μ.read a` for every a < 2^32; `readByte s (T + k) = permByte (μ.pages.get? k)` for every k < 2^20 | projection; determines μ up to `Equiv32` |
| `Fixed s` | the code is installed, the djump table is in memory, the base registers (B, T, djump table, context block) hold their bases, `exitReg` holds `exitAddr`, and `Cfg s` holds | not about PVM state |
| `AtPvm s i ϱ ϱ̃ φ μ` | `Fixed`, `pc = entry ϱ̃ i`, `gpr gasReg = ϱ`, `RegsRel`, `MemRel` | ϱ̃ is read from which entry the pc is at |
| `AtExit s r` | `Fixed`, `pc = exitAddr`, and the context block holds (`statusWords r.status`, r.pc, r.gas, r.charged, r.regs); `MemRel s r.mem` | `statusWords` is injective by construction |
| `Called s i ϱ ϱ̃ φ μ` | `Fixed`, `pc = callAddr`, and the context block holds (ı : u64, ϱ, ϱ̃, φ) and, in word 18, the entry address `entry ϱ̃ ı`; `MemRel` | what the host loop writes before a call (word 18 from the module's entry tables with the panic stub beyond them, as `place` does) |
| `Segment s n` | the first n steps never reach `exitAddr`, and every byte outside the writable area is unchanged at every step ≤ n | — |

**Determinacy (the analogue of bridge injectivity), owed by the core child:**
- `RelDeterminate`: if one state is `AtPvm` for two PVM states, they have the same entry, ϱ and φ,
  and μ is equal up to `Equiv32`.
- `ExitDeterminate`: the same for `AtExit`.
- `LayoutSpec` adds that the entries of distinct valid indices, and the two entries of one index,
  are distinct. So on valid indices `AtPvm` also determines (ı, ϱ̃).
- All invalid indices share the panic stub. That is lossless for the claim, because Ψ behaves
  identically on every one of them (☇, ı = 0, nothing else changed). It does mean `AtPvm` is not
  injective in ı there; see decision D4.

**`Equiv32`** (decision D1):

```lean
def Equiv32 (μ ν : Memory) : Prop :=
  (∀ k, k < 2^20 → μ.pages.get? k = ν.pages.get? k) ∧ ∀ i, μ.read i = ν.read i
```

- jam-lean's `Memory.Equiv` is the paper's equality, but it also compares page entries at
  indices ≥ 2^20. No index in $\mathbb{N}_{2^{32}}$ can reach those: `readable` and `writable` are
  only asked about `i mod 2^32`.
- jam-lean's `Memory` can also hold explicit zero bytes, which `=` distinguishes and `read`
  doesn't.
- A flat native memory can represent neither, so the conclusion uses `Equiv32`.
- GP's $\mathbb{M}$ has neither feature, so `Equiv32` is exactly the paper's equality.

### 2.4 One instruction (`InstrPost`, `InstrOK`)

What the native code of index i must reach, starting from `AtPvm s i ϱ ⊤ φ μ`. This is jam-lean's
Ψ₁ with the gas stage already passed (`Program.freeStep`), read the way `PVM.runFuel` reads it:

| `freeStep` status | Native state after the template | Source |
|---|---|---|
| ▸ to ı′, φ′, μ′ | `AtPvm ı′ ϱ (¬ T(ζ_i)) φ′ μ′`. This is `entryL ı′` after a non-terminator and `entryC ı′` after a terminator. If ı′ is not a valid start (a fallthrough past the end), it is the panic stub | `step`'s ϱ̃* formula; `runFuel`'s next deblob |
| ∎ | `AtExit ⟨∎, 0, ϱ, ⊥, φ′, μ′⟩` | `runFuel` (#588) |
| ☇ | `AtExit ⟨☇, 0, ϱ, ⊥, φ′, μ′⟩`, with **φ′**, not φ (see below) | `runFuel`, `finalState` |
| F a | `AtExit ⟨F a, i, ϱ, ⊤, φ, μ⟩`: the state before the step | `runFuel`'s `_` case; `exec_exit` |
| ħ h | `AtExit ⟨ħ h, i, ϱ, ⊤, φ, μ⟩` | the same; `ecalli` is not a terminator, so ϱ̃ stays ⊤ |

Here ϱ is the gas already charged; templates never touch `gasReg`. ϱ̃ in the F and ħ rows is stated
as Ψ₁ computes it, `¬(T(ζ_i) ∧ continuesOrHost ε)`, so the obligation is literally jam-lean's
rule. `InstrOK p i` quantifies this over every `P` with `deblob p i = some P`. It also requires
`0 < n` and `Segment s n`.

**Facts the templates must honour** (from `Spec.Pvm.exec_*`; they matter for exactness):
- **`load_imm_jump_ind a b x y`** computes the djump address from the **old** φ_B and writes
  φ_A := x **even when the jump halts or panics** (`Spec.Pvm.exec_loadImmJumpInd`). With a = b
  the order matters: read first, then write.
- **`load_imm_jump`** writes φ_A before `sjump` decides. A panicking target still leaves the write
  in the ☇ result's φ′.
- **A memory exception is decided before the effect.** It is the least inaccessible raw index,
  reduced mod 2^32. Below 2^16 it is ☇, else F at that index's page base
  (`memoryException`, `Spec.Pvm.memoryException_range`). The fast path covers an access within
  one page that does not wrap; everything else goes to the shared slow path.
- **djump**: a = 2^32 − 2^16 halts. a = 0, a odd, or a > 2|𝐣| panics. Otherwise the table entry
  at a/2 − 1 is used (`Spec.Pvm.djump_eq`).

### 2.5 Gas (`ChargeOK`)

From `AtPvm s i ϱ ⊥ φ μ`, for valid i, with cost = ϱ^Δ(𝔏(i)) = `P.blockCost (P.blockStartOf i)`:
- if ϱ ≥ cost, reach `AtPvm i (ϱ − cost) ⊤ φ μ`: the same index, now at its no-charge entry;
- else reach `AtExit ⟨∞, i, ϱ, ⊥, φ, μ⟩`: the gas is unchanged and ı is **this** index (a block
  start, or a mid-block entry index).

This is `Program.chargeGas` with ϱ̃ = ⊥, case for case. The charge happens on block entry: every
continuing terminator clears ϱ̃, so its successor is entered at `entryC`. The emitted code holds
only the constant cost, computed at compile time by `gas::block_cost`
(`Refines.JamPvm.Gas.block_cost_spec`). That theorem's `U64` result also gives cost < 2^64, which
`ChargeTemplateOK` needs.

**Host calls.** `ecalli` exits with ϱ̃ = ⊤. Ψ_H re-enters at ı + 1 + skip(ı) with ϱ̃ kept
(`psiHFuel`: `r.charged`), so the re-entry is `entryL` and the block is not charged again. This
needs no special resume point: it is the general `entryL` of that index.

### 2.6 Control flow

**Static jumps and branches** are resolved at compile time through `staticResolve`: jam-lean's
`sjump` for `jump` and `load_imm_jump`, `branch … true` for the conditional branches, and `sjump`
to ı + 1 + skip(ı) for `fallthrough`. `branch … true` is (▸, b) exactly when b ∈ ϖ and
ı + 1 + skip(ı) ∈ ϖ.

`CtxFor` is the interface between the compiler and the templates. It says the context's
`target` is `entryC b` when the resolution is ▸, and the panic stub otherwise. With the panic stub
as target, the template panics unconditionally (after any register write the row makes).

```lean
structure Ctx where
  i : Nat; ins : Instr; term : Bool
  contAddr : BitVec 64      -- entry (¬term) (next i)
  target : BitVec 64        -- entryC b, or the panic stub
  layout : Layout
def CtxFor L panicStub P i c :=
  c.i = i ∧ c.layout = L ∧ P.decode i = some c.ins ∧ c.term = isTerminator (P.zeta i) ∧
  c.contAddr = L.entry (!c.term) (P.next i) ∧
  (∀ r, staticResolve P i c.ins = some r →
    c.target = (if r.1 = .cont then L.entryC r.2 else panicStub) ∧
    (r.1 = .cont → c.target ≠ panicStub) ∧ L.InCode c.target) ∧
  L.InCode (L.entryL i) ∧ (c.term = true → L.InCode c.contAddr) ∧
  DjumpTableFor L panicStub P
def Layout.InCode L a := (a - L.codeBase).toNat < L.code.length ∧ (a - L.codeBase).toNat % 4 = 0
```

The last three lines were added on 2026-11-29 for the control templates (2c) and approved by
@parent. A target that continues is never the panic stub. The no-charge entry, a terminator's
continuation and every resolved target are 4-aligned code addresses, which is what PC-relative
branches need. The djump table (`DjumpTableFor`, the same clause as `LayoutSpec`'s) is the one for
`P`, so `jump_ind` templates can bound-check against |𝐣|. The Rust `EmitCtx` gains
`djump_len = |𝐣|`; the table's base is a fixed register at run time.

**The dynamic jump table** is data in native memory, described by `LayoutSpec`: entry k is
`entryC 𝐣_k` if `P.isBlockStart 𝐣_k`, else the panic stub. Its contents are inside the theorem,
not trusted: Jitterbug's missed bugs were in exactly this table.

**Branch range.** ARM64 `B.cond` and `CBZ` reach ±1 MiB, and `B` ±128 MiB. A 2^25-byte PVM program
can compile to more native code than that. The backend chooses long forms by distance, from an
upper bound on template sizes, so the compiler lays code out in two passes over fixed sizes. The
core only sees "the bytes implement a jump to `target`". This is the compiler and encoder
children's design choice. The far form (2026-11-29, C-e/f, approved by @parent) is position-independent
and has no distance limit: `ADR X16, #0 ; MOVZ/MOVK X17, (t − here) ; ADD X16, X16, X17 ; BR X16`.
It replaces an ADRP-based form, which had a ±4 GiB limit and needed 4 KiB alignment. No core
statement changes.

### 2.7 Exits

| Exit | ε | ı | ϱ | ϱ̃ | φ, μ | Raised by |
|---|---|---|---|---|---|---|
| halt | ∎ | 0 | as charged | ⊥ | after the step | djump template (a = 2^32 − 2^16) |
| panic | ☇ | 0 | as charged | ⊥ | after the step (φ′ may hold a write) | `trap`, a failed static check, djump, a memory check below 2^16, the panic stub |
| out of gas | ∞ | the entry index | unchanged | ⊥ | unchanged | the charge sequence |
| fault | F (page base) | i | as charged | ⊤ | before the step | the memory slow path |
| host | ħ h | i | as charged | ⊤ | before the step (`ecalli` changes nothing) | the `ecalli` template |

Every exit goes through an exit stub. The stub writes the context block and returns to
`exitAddr`.

---

## 3. The theorems (`RecompilerCore/Core.lean`)

### 3.1 The core simulation

```lean
def CoreSimulation (T) (L) (p : ByteArray) : Prop :=
  ∀ s i gas ch φ μ, AtPvm T L s i gas ch φ μ →
    ∃ n, Segment T L s n ∧ AtExit T L (T.isa.run n s) (psi p i gas ch φ μ)

def core_simulation (T) (L) (p) : Prop :=
  T.WellFormed → LayoutDisjoint L →
  (∀ i, ChargeOK T L p i ∧ InstrOK T L p i ∧ PanicEntryOK T L p i) →
  CoreSimulation T L p
```

- **Total.** The run reaches the exit; there is no fuel and no "resource limit" escape.
- **Exact.** `AtExit` holds of jam-lean's `psi` result itself, not of something approximating it.
- **For every ı : ℕ, every ϱ, ϱ̃, φ and every μ.** `MemRel` needs no invariant on μ.

### 3.2 Proof plan for `core_simulation` (for the core child; not done)

1. Strong induction on `runMeasure p i gas ch`.
2. If `deblob p i = none`, use `PanicEntryOK`; this matches `Spec.Pvm.psi_eq`'s `none` branch.
3. Otherwise unfold `psi` once (`Spec.Pvm.psi_eq`).
4. Split `P.step` into the gas stage and `freeStep` (**new** `Spec.Pvm.step_split`, below).
5. If ϱ̃ = ⊥, use `ChargeOK`; the ∞ branch matches `runFuel`'s exit. Then use `InstrOK` at ϱ̃ = ⊤.
6. On ▸, `Spec.Pvm.step_measure_lt` gives the decrease, and the induction hypothesis applies at
   (ı′, ϱ′, ¬T(ζ_i)).
7. Segments compose: the sum of the step counts, with confinement transitive.

`psi_freeRun` is not needed. The direct induction keeps gas exact, and gas is part of the result.

### 3.3 From the backend to the core obligations

```lean
def core_obligations_of_backend (B : Backend) (p) : Prop :=
  CodeSub T → LayoutSpec L B p → TemplateOK T B → ChargeTemplateOK T B → StubsOK T B →
  (∀ i, ChargeOK T L p i ∧ InstrOK T L p i ∧ PanicEntryOK T L p i) ∧ CallOK T L
```

- `TemplateOK T B`: for every `L, P, i, c` with `CtxFor L … P i c`, and every state where
  `B.emitInstr c` is at `entryL i`, the stubs are installed and `AtPvm s i ϱ ⊤ φ μ` holds, the
  model reaches `InstrPost` within a `Segment`.
  - It is stated for **every context the compiler can produce**, not for one program.
  - ARM64 discharges it once per instruction form, at assembly level, with the encoder lemma
    turning assembly into bytes.
- `ChargeTemplateOK`: for every (i, cost < 2^64), the charge sequence implements `ChargeOK`'s two
  cases, with jam-lean's arithmetic: `UInt64.ofNat (ϱ − cost)`.
- `StubsOK`:
  - the panic stub, entered as an entry, exits ☇ with nothing else changed;
  - the entry stub meets `CallOK`, i.e. from `Called` it reaches `AtPvm`. An ı ≥ |𝐜| goes to the
    panic stub through the layout.
- **Layout facts given to the per-target obligations** (added 2026-11-29, approved by @parent).
  `TemplateOK`, `ChargeTemplateOK` and both halves of `StubsOK` also receive:
  - `CodeHas` for their own bytes and for the stubs;
  - `ExitOutsideCode L`.
  Without these, no template could prove `Segment`'s "no earlier arrival at `exitAddr`": nothing
  separated `exitAddr` from the template's addresses. The core discharges them from
  `LayoutSpec`, so no top-level statement changes. In the same change, `Target` gained
  `ctxBaseReg`, and `Fixed` says it holds `ctxBase`, so the exit stubs can find the context block.
- **Two more, approved by @parent (2026-11-29):**
  - **`LayoutDisjoint L`**, given to all three obligations. Stores and exit stubs need it to show
    that the page table, the djump table and the context block are untouched.
  - **The continuation of a non-terminator is the next byte**, given to `TemplateOK`:
    `c.term = false → c.contAddr = L.entryL i + |B.emitInstr c|`. Such a template then needs no
    closing jump.
  - Both are conjuncts of `LayoutSpec`, which the compiler proves, and the core passes them on.
- **Two more, approved by @parent (2026-11-29, from 2b and 2c):**
  - **`L.InCode (B.stubBase L)`**, given to all three obligations: the stubs start at a 4-aligned
    code address. Together with `CodeHas` of the stubs, this puts every stub entry (panic, exit,
    memory slow path) at a 4-aligned code address, which `BL`'s ±128 MiB range needs in the near
    case.
  - **`i < 2^32`**, given to `TemplateOK` and `ChargeTemplateOK`: `EmitCtx.i` is a `u32`, and fault
    and host exits report ı exactly. The compiler gets it from deblob's |𝐜| ≤ 2^25.
  - Both are conjuncts of `LayoutSpec`.
- **Three more, approved by @parent and Adam (2026-11-29, from 2d):**
  - **`Target.exitReg`** (X24 on ARM64). `Fixed` says it holds `exitAddr`, so the exit stub can return
    with `BR exitReg`. `WellFormed` says it is distinct from the PVM registers, ϱ and the bases. The
    trampoline sets it (`NativeCall`, item 1).
  - **`Called` gains `readWord (ctxWord 18) = L.entry ϱ̃ ı`**: the host loop writes the entry address
    into context word 18 (from the entry tables, the panic stub beyond them, as `place` computes it),
    so the entry stub needs no table lookup. Word 19 stays unused.
  - **`ChargeTemplateOK` gains `L.InCode (L.entryL i)`**, which the core discharges from `CtxFor`,
    and **`L.InCode (L.entryC i)`** (C1', requested by 2d), which `LayoutSpec` states for every
    valid i: charge sequences sit at 4-aligned code offsets.
  - **`Layout.CodeHas a bs` requires a 4-aligned offset and `bs.length % 4 = 0`** (found by 2d):
    without it `CodeSub` is false for a word-based `CodeAt` such as ARM64's. Every target's
    instructions are 4-byte words, and the compiler lays everything out at multiples of 4.
  - The compiler can promise the second because templates are laid out contiguously:
    `[stubs][L_0 L_1 …][C_0 C_1 …]`, with each charge sequence `C_i` ending in a branch to its
    template. For a valid blob, a non-terminator's next index is always a valid start: 𝔳_blob's
    walk visits every opcode-mask position and requires a terminator last.
- `LayoutSpec L B p` is the compiler's obligation:
  - the stubs are placed, at a 4-aligned code address;
  - every index where deblob fails has both entries at the panic stub;
  - every valid i has `B.emitInstr c` (with `CtxFor`) at `entryL i`, and
    `B.emitCharge L i (P.blockCost (P.blockStartOf i))` at `entryC i` (a 4-aligned code
    address), with that cost < 2^64
    (which `ChargeTemplateOK` needs; the compiler gets it from `block_cost_spec`'s `U64` result),
    and i < 2^32;
  - the djump table is as in §2.6;
  - the entries of valid indices are distinct;
  - `ExitOutsideCode`: `exitAddr` is outside the code, and the code does not wrap around 2^64.

### 3.4 End to end, for one target

```lean
structure Compiler where                      -- the Lean-level face of the Rust compiler
  Module : Type
  compile : ByteArray → Option Module         -- Aeneas: compile::<Arm64>, Result-valued
  Bases : Type
  place : Module → Bases → Option Layout      -- proved runtime constructor, checks LayoutDisjoint

def CallSimulation T L p : Prop :=
  ∀ s (i gas : UInt64) ch φ μ, Called T L s i gas ch φ μ →
    ∃ n, Segment T L s n ∧ AtExit T L (T.isa.run n s) (psi p i.toNat gas ch φ μ)

def compile_correct T (C : Compiler) : Prop :=
  T.WellFormed ∧
  ∀ p m bases L, C.compile p = some m → C.place m bases = some L → CallSimulation T L p

def compile_total (C : Compiler) : Prop := ∀ p, ∃ m, C.compile p = some m
```

- **Every blob, not only those deblob accepts.** A rejected blob compiles to a module whose every
  entry is the panic stub, which is what Ψ does with it.
- **ı is a `u64` at the call boundary.** Indices ≥ 2^64 cannot be passed, and are not covered;
  `psi_spec` has the same limit with `usize`. Ψ_H only produces ı ≤ |𝐜| ≤ 2^25.
- **Composition:** `compile_correct` for ARM64 follows from `core_simulation`,
  `core_obligations_of_backend`, the ARM64 `TemplateOK`/`ChargeTemplateOK`/`StubsOK`/`CodeSub`
  instances, and the compiler's `LayoutSpec` for every output. That last fact is the Aeneas
  theorem about `compile` and `place`.

### 3.5 Ψ_H, around the native module

The native module implements Ψ. The host loop Ψ*_H is Rust: a sibling of today's `psi_h`, proved
via Aeneas like it.
- It writes the context block, calls the module, and reads the exit.
- On ħ it calls the handler and re-enters at `next(ı)` with ϱ̃ kept.
- The native call is an `unsafe` call through a code pointer, so Aeneas cannot translate it. It
  appears as an opaque `runNative` with a hypothesis:

```lean
def NativeCall T L runNative : Prop :=      -- H6: the trusted boundary, as a stated hypothesis
  ∀ s, (∃ n, pc (run n s) = L.exitAddr) →
    ∃ n, (∀ k < n, pc (run k s) ≠ L.exitAddr) ∧ runNative s = run n s

def psiH_native_correct T hostLoop HostRefinesNative C : Prop :=
  ∀ p m bases L f runNative s0 (i gas : UInt64) ch φ μ x,
    C.compile p = some m → C.place m bases = some L →
    NativeCall T L runNative → HostRefinesNative f → f.GasNonIncreasing → Fixed T L s0 →
    let r := hostLoop p runNative s0 i gas ch φ μ x
    let q := psiHStar p i.toNat gas ch φ μ f x
    r.status = q.status ∧ r.pc = q.pc ∧ r.gas = q.gas ∧ r.charged = q.charged ∧
    r.regs = q.regs ∧ Equiv32 r.mem q.mem ∧ r.ctx = q.ctx
```

- **Termination.** The loop terminates by `psi_host_measure`, as today's `psi_h` does.
- **Where μ lives.** In the sketch the host loop takes μ as a jam-lean `Memory`. In the real
  statement μ lives in the native region, and host functions read and write it through
  accessors. `HostRefinesNative` (the native-memory analogue of `Bridge.Pvm.HostRefines`) is
  stated over those accessors. Its exact form belongs to the runtime child together with the
  page-table memory child (§6, piece 4).
- **No congruence assumption.** Neither Ψ nor the handler needs to respect `Equiv32`, because the
  proof carries jam-lean's exact memory through `MemRel` (§6.2, after item 7).
- **Ψ_M** follows as today's `psi_m_spec` does: Y, then Ψ_H, then R. R needs
  `invocationResult_congr32` (§6.2 item 6). The runtime child builds the
  initial region and page table from `standardInit`'s output.

### 3.6 What these statements do not prove

- That the ISA model matches the CPU, or that the loader, the OS and the trampoline behave as
  stated (§4).
- Anything about host functions Ω_*: they stay a parameter, as today.
- Timing, side channels, and performance.
- Concurrency: the module runs single-threaded, with exclusive access to its region.
- Behaviour from states that are not `Called`, for example a corrupted context block.
- ı ≥ 2^64 at the call boundary.
- That jam-lean models GP v0.8.1 faithfully. As everywhere in this repo, that is assumed.

---

## 4. What is trusted

The claim is about the ISA model. These link it to the running node. None is proved; each is to
be listed in README's trusted base when work starts. That listing is the scoping report's open
question 1, for Adam.

| Trusted item | What exactly | Mitigation |
|---|---|---|
| **The ISA model** | LNSym's semantics of each instruction we emit (and its fetch/decode) matches Armv8-A. That includes the instructions the LNSym child adds (`MSUB`, `SMULH`, `UMULH`, `UDIV`, `SDIV`, `CLZ`, `RBIT`, register-offset `LDR`/`STR`) | Validated against sail-arm and AArch64 hardware (LNSym co-simulation) for the emitted subset. A later option: prove each emitted instruction's LNSym semantics equal to sail-arm's `execute_*` |
| **LNSym's Harvard program map** | Real ARM64 fetches from memory; LNSym fetches from a separate map | Sound only because the code is never written. `Segment` proves the module writes only the region and the context block; `LayoutDisjoint` keeps the code outside both; the loader maps the code read-execute only (W^X). The host loop must not write the code either |
| **The CPU** | Conforms to Armv8.0-A for the emitted subset (no FEAT_CSSC or other optional features) | — |
| **The loader and icache maintenance** | Maps the code at `codeBase` read-execute; writes the djump table; reserves and zero-fills the 4 GiB region and the page table at the chosen bases; does `DC CVAU`, `DSB ISH`, `IC IVAU`, `DSB ISH`, `ISB` after writing code. Establishes `Fixed` | Small, tested (difftest on hardware/QEMU), not proved. CakeML's `code_installed` is the same kind of hypothesis |
| **The OS** | Preemption and signals restore registers and memory exactly; no other thread writes the region, the page table or the context block during a call; the platform register x18 is not used by our code (Apple reserves it) | — |
| **The call boundary** | Rust's `extern "C"` call reaches `callAddr` with the context block as written, and control returns to Rust at the first arrival at `exitAddr` (`NativeCall`, H6). The entry and exit stubs themselves are emitted and **proved** like templates | — |
| As today | rustc/LLVM, Charon, Aeneas and its standard-library models (the compiler and the host loop run as compiled Rust); the Lean kernel | difftest |

**Not trusted (inside the proof):** the encoder, the templates, the charge constants, the entry
and djump tables, the bounds-check sequences, the memory slow path, the stubs, the layout
arithmetic and the branch-form choices.

---

## 5. Hypotheses

Every hypothesis of the final statements, with its discharge and a witness plan. "Witness" means a
concrete instance plus a corollary applying the theorem to it (CLAUDE.md: "Hypotheses must be
honest").

| # | Hypothesis | Carried by | Discharge | Witness plan |
|---|---|---|---|---|
| H1 | `Called T L s i ϱ ϱ̃ φ μ` (contains `Fixed`) | `CallSimulation`, `compile_correct` | Not an assumption about the input: it names the native state that represents the input. The trusted loader and the host loop establish it; the host loop's part is proved in `psiH_native_correct` | `exists_called`: build an LNSym `ArmState` from (L, ı, ϱ, ϱ̃, φ, μ). The program map is `L.code`, memory follows `MemRel` and the context block, and the error field is none. Corollaries `compile_correct_trap` (a one-`trap` blob) and `compile_correct_add_halt` (`add_64` then a djump to 2^32 − 2^16) apply the theorem to it |
| H2 | `T.Cfg` (inside `Fixed`) | the same | Per target. LNSym: `read_err s = .None`, plus anything the LNSym extension needs (to confirm with that child). Preserved by every template | The state from H1 |
| H3 | `LayoutDisjoint L` | `core_simulation` | Not a hypothesis of `compile_correct`: it quantifies only over layouts that `place`, the checked constructor, returns. `place_spec` proves `place m b = some L → LayoutDisjoint L`, and `place` succeeds for some bases | `place_ok_example`: concrete bases, e.g. region at 2^40, page table, context block, djump table and code above it |
| H4 | `T.WellFormed`, `CodeSub T` | glue | Proved per target (LNSym: X0–X12 for φ, distinct reserved registers; program-map lookup). Not hypotheses of the final theorem | — |
| H5 | `h64 : 2^32 < Usize.max` | the compiler's Aeneas theorems (`LayoutSpec`, `compile_total`, `place_spec`) | **64-bit target; not discharged in Lean**, as for every `jam-pvm` theorem | as today (`hlen_of_small` shows the bounds it feeds are satisfiable) |
| H6 | `NativeCall T L runNative` | `psiH_native_correct` | **The trusted boundary as a stated hypothesis.** Not dischargeable in Lean: it says the CPU, the OS and the trampoline behave as the model up to the first return. Listed in README's preconditions table as "trusted (§4)" | `runNative_model := run to the first arrival` (computable from `CallSimulation`'s n). Corollaries `psiH_native_null`, `psiH_native_counting` apply the theorem with it |
| H7 | `HostRefinesNative f`, `f.GasNonIncreasing` | `psiH_native_correct` | Parameters, as for today's `psi_h_spec`. Discharged per host function when Ω_* are proved | Re-prove `NullHost`, `PanicHost`, `CountingHost` against the native accessors (`null_host_refines_native`, …) |

**Hypotheses deliberately absent:**
- No `MemInv`: native memory is total.
- No bound on ϱ, φ or μ.
- No bound on the blob: `compile_total`, with `deblob`'s Z_C = 2^25 bounding the code; native
  code size < 2^64 follows from the maximum template size.
- No hypothesis on the charge constants: `block_cost_spec` gives them, below 2^64.
- No "program is valid" premise.

If the core or template proofs turn out to need anything else, that is a new hypothesis and goes to
@parent before use.

---

## 6. Reuse

### 6.1 Existing facts reused

| Fact | Used by | For |
|---|---|---|
| `Refines.JamPvmBlob.parse_spec`, `v_blob_spec`, `deblob_spec`, `v_inst_spec` | compiler | deciding valid and invalid blobs and indices: which entries are the panic stub |
| `Refines.JamPvm.decode_spec`, `instr_toLean_injective`, `imm_toNat` | compiler | `CtxFor`'s `P.decode i = some c.ins` |
| `Refines.JamPvm.next_spec`, `is_terminator_spec` | compiler | `contAddr`, `term` |
| `Refines.JamPvm.is_block_start_spec`, `is_block_start_int_spec`, `sjump_spec`, `branch_spec` | compiler | `staticResolve` targets; djump table entries |
| `Refines.JamPvm.block_start_of_spec`, `Refines.JamPvm.Gas.block_cost_spec` | compiler | the charge constant ϱ^Δ(𝔏(i)), and that it is < 2^64 |
| `Refines.JamPvm.psi_bounds`, `Gas.hlen_of_deblob` | compiler | the `hc`/`hi`/`hlen` side conditions of the above |
| `Spec.Pvm.psi_eq`, `step_eq`, `step_measure_lt`, `deblob_lt` | core | the induction (§3.2) |
| `Spec.Pvm.GasCharge.chargeGas_eq` | core, charge template | `ChargeOK`'s two cases |
| `Spec.Pvm.exec_*` (Exec.lean: 17 row forms, `exec_exit`, `step_exit_frame`, `djump_eq`, `djump_halt`, `sjump_eq`, `branch_eq`) | templates | each template's jam-lean side, without unfolding jam-lean |
| `Spec.Pvm.exec_load*`/`exec_store*`, `loadMut`, `storeMut`, `finalState_panic`/`finalState_fault`, `readN_congr`, `writeN_congr` (ExecMem.lean) | memory templates | the 30 memory rows |
| `Spec.Pvm.memoryException_range`, `exceptionAt`, `accessible_of_page` (Memory.lean) | memory slow path | the exact fault and panic address |
| `Spec.Pvm.row_*`, `bitwise_*`, `rotl_eq`, `rotr_eq`, `divRtz_eq`, `smod_eq` (Alu.lean) | ALU templates | row semantics as Int/BitVec operations |
| `Spec.Pvm.PsiH.psiHStar_eq`, `blobNext_of_parse`, `psi_host_pc_lt`, `host_measure_lt` | runtime | the host loop, as in `psi_h_spec` |
| `Refines.JamPvmInit.standard_init_spec` | runtime | the initial region and page table for Ψ_M |

**Not reused:** the Rust interpreter's `exec::step` and `exec::psi` (the native code replaces
them), and `memory.rs`'s sorted-map representation (native memory is flat).

### 6.2 New jam-lean-side Spec lemmas needed (stated and proved once, in `lean/Spec/Recomp/`)

1. **`step_split`**: `P.step i ϱ ϱ̃ φ μ` is (∞, i, ϱ, ⊥, φ, μ) when `chargeGas` says ∞. Otherwise
   it is `freeStep`'s (ε, ı′, φ′, μ′) with gas `(chargeGas …).2.1` and ϱ̃ =
   `¬(T(ζ_i) ∧ continuesOrHost ε)`. This is a Spec-layer form of jam-lean's `step_eq_freeStep`
   that also covers the ∞ case.
2. **`freeStep_eq`**: `freeStep` as `finalState .cont` of the decoded row (the Spec wrapper, so
   templates never unfold `Program.freeStep`).
3. **BitVec forms of the ALU rows**: `row_<op>_bv`, each `threeRegAlu`/`twoRegImmAlu`/`twoRegAlu`
   row as a `BitVec 64` expression, for the ISA side. The existing `row_*` lemmas are about
   `Int`/`Nat` readings. These are new and target-neutral: the RV64 path would reuse them.
4. **Single-page fast path**: for an access of n ∈ {1, 2, 4, 8} octets at raw index A, with
   `A mod 2^32 mod 2^12 + n ≤ 2^12`, `memoryException` is `none` iff that page is readable
   (writable) and otherwise reports that page. A corollary of `memoryException_range` and
   `accessible_of_page`.
5. **`Equiv32` facts**: `Equiv32` is an equivalence; `Memory.Equiv → Equiv32`; and `MemRel`
   determines μ up to `Equiv32`. These are bridge-level, not jam-lean.
6. **`invocationResult_congr32`** (needed for Ψ_M). If μ ≈₃₂ ν (and the other fields are equal),
   R gives the same (u, output, x). **Provable from jam-lean's definitions:**
   - `rangeReadable` asks `readable` only when a + n ≤ 2^32, so only about pages below 2^20;
   - `readN` goes through `read`, which `Equiv32` fixes.
7. **`psi_congr32`** (optional; see below). If μ ≈₃₂ ν, then Ψ from μ and from ν gives the same
   ε, ı, ϱ, ϱ̃ and φ, and final memories that are ≈₃₂. **Provable from jam-lean's definitions** by
   induction on `runMeasure`, using `psi_eq` and `step_eq`:
   - `Program.exec` touches μ only through `Memory.read`, `readN`, `write` and `writeN` (it never
     calls `setPages`);
   - `write` preserves ≈₃₂: pages are unchanged and reads agree pointwise;
   - `memoryException` asks `readable`/`writable` only at `i mod 2^32`, i.e. pages below 2^20.

**Do Ψ_H and Ψ_M need Ψ and the host functions to respect `Equiv32`?** Ψ_H does not. Ψ_M needs
only R (item 6). The reason is that `MemRel` is a *relation*, not an abstraction function, so the
host-loop proof always carries jam-lean's exact memory:
- **The induction invariant** of the host-loop proof is "the native state is `MemRel`-related to
  the exact μₖ of jam-lean's Ψ*_H".
- **A native call.** `CallSimulation` relates the exit state to Ψ's exact result memory, not to a
  memory equivalent to it.
- **A handler call.** `HostRefinesNative f` is stated relationally: if the native region
  represents μ, the native handler leaves it representing `(f h g φ μ x).mem`. It is applied to
  jam-lean's exact μ, so no congruence of f is used.
- **Where ≈₃₂ appears.** Only where the Rust reads a final memory *value* out of the native region.
  There, determinacy (`MemRel` determines μ up to ≈₃₂) gives `Equiv32 r.mem q.mem`.
- **Ψ_M.** R is computed by Rust reading the native region, so it needs item 6: R depends on μ only
  up to ≈₃₂.

A congruence of the host functions themselves (f respects ≈₃₂) is therefore **not** needed. It
would be a new hypothesis on the handler parameter, not provable for an arbitrary `HostFn`, and
this formulation avoids it. Item 7 is not on the main path. It is listed because it is cheap, and
a later Ψ_M or accumulate composition that passes a memory *value* between invocations would
need it.

---

## 7. Decomposition into independent pieces

Each piece owns its files; no two pieces edit the same file. Interfaces are the definitions in
`lean/Spike/RecompilerCore/`, moved into the main build once reviewed (decision D6).

| # | Piece | Owns | Delivers | Consumes | Can start |
|---|---|---|---|---|---|
| 1 | **Core theorem** | `lean/Recomp/Core/{Isa,Relation,Obligations,Core}.lean`, `lean/Spec/Recomp/*` | `core_simulation`, `core_obligations_of_backend`, `RelDeterminate`, `ExitDeterminate`, the Spec lemmas of §6.2 (1, 2, 5) | jam-lean `Spec` | after statement review |
| 2 | **ARM64 templates** (split by group: 2a ALU, 2b memory and slow path, 2c control and djump, 2d `ecalli`/`trap`/`fallthrough`/`load_imm*`, charge sequence, stubs) | `crates/jam-recomp-arm64/src/templates/<group>.rs` (the emit functions), `lean/Recomp/Arm64/Templates/<Group>.lean` | the `Target` instance (`regMap`, `Cfg`), `WellFormed`, `CodeSub`, `TemplateOK`, `ChargeTemplateOK`, `StubsOK`; the Spec lemmas of §6.2 (3, 4) | piece 1's interface; the LNSym extension child's instructions; piece 3's `ArmInst` and its encoder lemma | after review; 2a can start now against LNSym's existing ALU |
| 3 | **Encoder** | `crates/jam-recomp-arm64/src/encode.rs`, `lean/Refines/JamRecompArm64/Encode.lean` | `ArmInst` (the emitted subset), `encode : ArmInst → u32`, and for every x in the subset, LNSym's `decode_raw_inst (encode x)` = `lnsymOf x` (a logic-free, injective bridge). Little-endian bytes. Branch forms by distance | LNSym's decoder (and the extension child's new instructions) | now |
| 4 | **Runtime and memory** | `crates/jam-recomp-rt/` (host loop `psi_h_native`, `place`, native-memory accessors, the loader), `lean/Refines/JamRecompRt/*` | `psiH_native_correct` (with `runNative` opaque and H6), `place_spec` (H3), `exists_called` and the witnesses for H1, H6 and H7, the context block layout; difftest on AArch64 hardware or QEMU against the interpreter and the vectors | piece 1's relations; **the page-table memory child's design** (`MemRel` and `permByte` are the shared interface) | after review, in step with the page-table child |
| 5 | **The Rust compiler** | `crates/jam-recomp/` (target-neutral driver, generic over a `Backend` trait), `lean/Refines/JamRecomp/*` | `compile_total`, `LayoutSpec` for every output, two-pass layout over fixed template sizes, entry and djump tables | piece 1's `Ctx`, `CtxFor`, `LayoutSpec`; `jam-pvm`'s theorems (§6.1); the backend trait instance from pieces 2 and 3 | after review |

**The ARM64 end-to-end theorem** is a final, small integration step: compose 1, 2, 3 and 5 as in
§3.4. Then add piece 4 for Ψ_H and Ψ_M.

**Order.**
1. Review these statements.
2. Freeze piece 1's definitions, copied into the main build without the proofs.
3. Run pieces 1–5 in parallel. Template group 2a and the encoder (3) can start now.
4. Integrate, then audit before any claim.

**Estimates (rough, my judgement):**
- piece 1: 3–5 weeks;
- piece 2: 6–10 weeks across 3–4 children, dominated by kernel-only bit-vector work, as the M0
  numbers suggest;
- piece 3: 2–3 weeks;
- piece 4: 4–6 weeks;
- piece 5: 4–6 weeks.

---

## 8. Decisions

All seven are decided. D1, D2, D3 and D5 changed what is claimed or assumed, so they went to Adam.

**Decided.**
- **Adam, 2026-11-29:** D1 (a), D2 (a), D3 (a) and D5 are accepted.
- **@parent, 2026-11-29:** D4 (a), D6 (a) and D7 (a) are accepted. For D6, the `lean-isa/` package
  depends on the LNSym fork `ascrivener/LNSym`.

The Equiv32 congruence lemmas that D1's composition needs are §6.2 items 6 and 7.

**What `NativeCall` (H6) covers, exactly** (D3, D5). It is the single stated hypothesis that ties
the Lean ISA model to the running node. `runNative s` equals the LNSym model run from `s` to its
first arrival at `exitAddr`. Assuming this assumes all of the following at once:
1. **The Rust-to-native ABI handoff.**
   - Rust's `extern "C"` call reaches `callAddr` with the context block as the host loop wrote it,
     and with the base registers set up as `Fixed` requires. The trampoline also sets `exitReg`
     (X24 on ARM64) to `exitAddr`.
   - Control returns to Rust at the first arrival at `exitAddr`, and Rust reads the context block
     and the region with the agreed layout.
   - The entry and exit stubs themselves are emitted code and are *proved*; only the call
     boundary is trusted.
2. **The OS.**
   - Preemption, context switches and signal delivery during the call restore every register and
     every byte the model observes exactly.
   - No other thread or process writes the PVM region, the page table, the djump table, the
     context block or the code during the call.
   - The platform register x18 is unused by our code.
3. **Code installation and the instruction cache** (OS-level steps only).
   - **Not trusted:** every value written. The relocated djump table, the entry addresses and the
     page-table bytes are computed by the runtime's `place` and the memory setup. These are Rust,
     proved via Aeneas equal to the Lean `place` (piece 4; decided by @parent, 2026-11-29).
   - **Trusted:** that those computed bytes land where the model says. The OS mapped the code at
     `codeBase` read-execute and never writable (W^X), and the bytes of `L.code` are what the
     program map (`s.program` on LNSym) holds. The computed djump table and page table are at their
     bases, and the 4 GiB region is reserved and zero-filled.
   - **Trusted:** the instruction cache. `DC CVAU`, `DSB ISH`, `IC IVAU`, `DSB ISH`, `ISB` ran after
     the code was written, so the CPU fetches exactly `L.code`.
   - Together these make `Fixed` true of the real machine at the call. They also make LNSym's
     separate program map faithful, given that `Segment` proves the module never writes the code.
4. **The CPU behaves as LNSym.**
   - For every instruction in the emitted subset, the hardware's effect on the registers, flags,
     pc and memory LNSym models is LNSym's `stepi` (including the instructions the LNSym extension
     child adds).
   - Nothing LNSym leaves out (exceptions, interrupts handled by the OS as in 2, system registers)
     changes those observations.
   - The CPU implements Armv8.0-A for that subset; no optional features are used.

README's preconditions table lists H6 as "trusted (see §4 of docs/recompiler-core.md)" against
`psiH_native_correct`. README's trusted base gains the LNSym model of the emitted subset, the
loader with its icache maintenance, the OS non-interference assumption, the CPU's conformance and
the call boundary (D5). Both README edits land with the first PR that adds a theorem carrying H6,
not with this docs PR.

| # | Question | Options | Recommendation |
|---|---|---|---|
| D1 (**decided: (a)**, Adam) | **Memory in the conclusion.** Flat native memory cannot tell explicit zeros apart, nor page entries ≥ 2^20 | (a) state μ up to `Equiv32`, GP's equality on $\mathbb{N}_{2^{32}}$; (b) require exact `=`, which forces a canonical μ and a hypothesis on the input | **(a)**. It is exactly the paper's equality, and no hypothesis on μ is needed |
| D2 (**decided: (a)**, Adam) | **ı at the call boundary** is a `u64` | (a) cover only ı < 2^64; (b) take a bignum ı | **(a)**, as `psi_spec` already does with `usize`; Ψ_H only produces ı ≤ 2^25 |
| D3 (**decided: (a)**, Adam) | **`NativeCall` (H6) is a new trusted assumption**, stated as a hypothesis | (a) list it in README's preconditions table as trusted; (b) also prove the stubs' ABI against an AAPCS64 model later | **(a) now, (b) optional later** |
| D4 (**decided: (a)**, @parent) | **All invalid indices share the panic stub**, so `AtPvm` is injective in ı only on valid indices | (a) accept (Ψ is identical on them); (b) one stub per index (bigger code, no benefit) | **(a)** |
| D5 (**decided: add**, Adam) | **New trusted components** (§4): LNSym (and its extensions), the loader and icache flush, the OS, the CPU's conformance, the Harvard-model argument | add to README's trusted base when piece 2 starts | **add them**; this is the scoping report's open question 1 |
| D6 (**decided: (a)**, @parent) | **Moving the interface into the main build** needs LNSym as a `lean/` dependency, which is a new dependency. Pieces 2–5 then depend on it | (a) a separate `lean-isa/` package for LNSym-dependent proofs, with the core in `lean/`; (b) everything in `lean/` | **(a)**: the core stays ISA-free, and its build stays fast |
| D7 (**decided: (a)**, @parent) | **Template layout** | (a) fixed-size templates with the branch form chosen by a distance bound (two passes); (b) relaxation to a fixed point | **(a)**: simpler to prove; the compiler and encoder children decide the details |

## 9. Confirmed since review, and still open

**`Cfg` for LNSym** (answered by the LNSym extension child, against `ascrivener/LNSym` at `ff95be4`):
- **The error field is the only configuration.** `Cfg s := read_err s = .None`. Add
  `Aligned (read_gpr 64 31#5 s) 4` (16-byte SP alignment) only if a template or stub uses SP as a
  base register.
- `stepi` is a no-op once an error is set. Every emitted instruction keeps the error unset exactly
  when its encoding avoids its class's `Unimplemented`/`Illegal` branches. That is a syntactic side
  condition on the encoder, proved once per encoding class. The only state-dependent check is SP
  alignment.
- **No PSTATE configuration is modelled.** There is no EL, endianness, SCTLR, MMU or alignment
  fault. NZCV is data, not configuration. Memory is a flat map with no faults, so PVM checks must be
  explicit, as designed.
- **Fetch reads `s.program`**, LNSym's separate program map, so `CodeAt` is "`s.program` holds the
  emitted words". The loader's assumption that the memory image equals `s.program` belongs to
  `NativeCall` (H6, item 3 in §8).
- **Register 31** is XZR or SP depending on the instruction, so `regMap` and the scratch registers
  avoid it.

**Done since review:**
- §6.2 items 6 and 7 are proved: `Spec.Recomp.invocationResult_congr32` and
  `Spec.Recomp.psi_agree32`.
- The core obligations are shown satisfiable by a toy PVM-level target:
  `RecompilerCore.Toy.toy_obligations`, applied in `toy_simulation` and `toy_psi`.

**Still open:**
- The exact `HostRefinesNative` form, which depends on the page-table memory child's accessors.
- Whether a 20-word context block is enough. The stubs may also need to save callee-saved
  registers; with SP-based saves, `Cfg` gains the alignment conjunct. Piece 2d decides.

## 10. The compiler's proof (piece 5)

**Theorem.** `Refines.JamRecompArm64.Lay.compile_spec : CompileSpec`: for every blob, on a 64-bit
target (`h64`), `compile` returns a module that, placed by `place` at any bases `BasesOK` accepts,
satisfies `LayoutSpec` for `arm64Backend`. Its corollary `compile_total` says `compile` never fails.

**Where (`lean/Refines/JamRecompArm64/`):**
- `Layout.lean`: the model `offL`/`entL`/`offC`/`entC` and `layout_spec`.
- `Emit.lean`, `Ctx.lean`: `push_insts_spec`, `resolve_spec` (= `staticResolve`), `instr_ctx_spec`,
  `charge_ctx_spec`, `template_at_spec`, `charge_at_spec`, `emit_all_spec`.
- `Compile.lean`, `Assemble.lean`: `stubs_only_spec`, `layoutSpec_stubs_only`.
- `Valid.lean`: `layoutSpec_valid` under the `Compiled` bundle; the valid-index conjunct is
  `Compiled.valid_index`.
- `CompileSpec.lean`: near/far (`size_near_le`, from `len_mono` and `charge_len_mono`),
  `emit_branch`, `compile_spec`, `compile_total`.
- `lean/Spec/Recomp/Walk.lean`: the Spec lemmas `next_valid_of_nonterm`, `decode_some_of_vInst`,
  `sjump_cont`, `branch_cont`, `vInst_of_isBlockStart`, `lt_of_vInst`.

**Depends on the template interface** (`Templates.lean`): `len_ok`, `emit_len`, `len_mono`,
`len_pos`, `charge_len_*`, `stub_offsets_in_range`. These are proved for each template group's
current emitter, and each group re-proves them when it replaces its file.

**Not covered here:** `place` is the Lean definition of the runtime's relocation (Rust proof:
piece 4); `TemplateOK`/`ChargeTemplateOK`/`StubsOK` are pieces 2–3.

**Decisions (all approved by @parent; A1 by Adam):** the interface PRs #74, #76 and #80; the template
obligations `len_mono`/`len_pos`/`charge_len_*`/`stub_offsets_in_range`; the entry stub at stub
offset 0.

**Status (2026-11-29, 16:15):**
- #84 merged (e81933f): `compile_spec`, `compile_total`, C1' and the `CodeHas` alignment.
- #91 merged (ea327d5): `lean-isa/RecompArm64/EndToEnd.lean`, with
  - `arm64_compile_correct` (over `CodeSub`/`TemplateOK`/`ChargeTemplateOK`/`StubsOK`);
  - `rows_cover` (every instruction is `AluRows ∨ isMemRow ∨ isCtrl`, the `templates::group` partition);
  - `templateOK_of_alu_mem_ctl`;
  - `arm64_compile_correct_of_groups` (ALU discharged, conditional on the rest).
- Templates.lean: alu (2a) and control (2c) sections are real; mem (2b) and misc (2d) are still placeholders.

**Open items for piece 5, in order:**
1. **`arm64_compile_correct'`, the hypothesis-free form.** Write it once these land, and switch the README "what's proved" row to it:
   - 2b's `Recomp.Arm64.Mem.Link.mem_templateOKOn_isMemRow : TemplateOKOn arm64Backend (isMemRow · = true)`, in its closed form after #88;
   - 2c's Rust link for control: `Recomp.Arm64.ControlRust.control_templateOKOn (hstub) : TemplateOKOn arm64Backend CtlRows`, where `CtlRows` is defeq to `isCtrl · = true` (branch `claude/recomp-control-hemit`). `hstub : ∀ L, CodeHas stubs → ExitOutsideCode → LayoutDisjoint → InCode stubBase → PanicOK L panicStub ∧ ExitOK L (exitStubOf L) ∧ ControlCtxOK L panicStub (exitStubOf L)` covers the stub blob only. I discharge it from #88 (`panicOK_holds`, `exitOK_holds`) plus the stub offsets being 4-aligned and in the code. 2c switches PanicOK/ExitOK to #88's StubSpec names once #88 lands;
   - 2d's #88: `ChargeTemplateOK`, `StubsOK` and `CodeSub target`.
2. **Piece 4, the recompiler runtime** (assigned to me by @parent, 2026-11-29; statement first). It has three parts:
   - Rust `place`: relocation, the djump table, guest memory and permissions from `jam-pvm` pmem, and the ctx block (ϱ, φ, word 18). Prove it gives the Lean `place`, `BasesOK` and `Called`.
   - The host loop: the native Ψ_H. Prove it equals jam-lean's Ψ_H/Ψ_M, reusing `psi_h_spec`'s structure.
   - The trusted trampoline: it loads X20–X24, calls and returns, with its contract stated as `NativeCall`.

   Send @parent the crate layout, theorem statements, bridges and the trusted contract before any proof. The branch is `claude/recomp-runtime`.

**Standing facts for the next session:**
- Merge queue protocol: read notifications before every merge, squash on green.
- 2a = session_01FAPLsdTfDsCtbBMTn8KW3z, 2b = …b1AiPHnF5Zgr59pbY, 2c = …aWEg8VA9aWAhMzNnT, 2d = …eMRTQZhGfGebAv2R8.
- Build: `lake build` in `lean/`, and `lake exe cache get` plus `lake build` in `lean-isa/`. AxiomCheck: `lake env lean AxiomCheck.lean` in each.
- Extraction: `scripts/extract.sh` (tools/bin has charon and aeneas).
