import RecompilerCore.Relation

/-!
# Obligations (docs/recompiler-core.md §2.4–2.7)

Two levels:

* **Core-level obligations** (`ChargeOK`, `InstrOK`, `PanicEntryOK`, `CallOK`) are about a placed
  module and a blob. The core theorem (`RecompilerCore.Core`) consumes exactly these.
* **Per-target obligations** (`TemplateOK`, `ChargeTemplateOK`, `StubsOK`) are about a backend's
  emit functions, for every context the compiler can produce. With the compiler's `LayoutSpec`
  they give the core-level obligations (`core_obligations_of_backend` in `Core.lean`).

Every obligation ends in a `Segment`: no early arrival at the return address, writes confined.
-/

namespace RecompilerCore

open PVM

variable (T : Target) (L : Layout)

/-! ## What one Ψ₁ step must reach (shared by the obligations) -/

/-- Where the machine must be after the native code of the instruction at `i` ran from a state
    representing (i, ϱ, ⊤, φ, μ). This is jam-lean's Ψ₁ with the gas stage already passed
    (`Program.freeStep`), read the way `PVM.runFuel` reads it:

* ▸ to ı': at the entry for ı' with ϱ unchanged and ϱ̃ = ⊤ unless `i` is a terminator;
* ∎ or ☇: at the exit, ı = 0, ϱ̃ = ⊥, with the step's registers and memory;
* F or ħ: at the exit, ı = i, with the registers and memory from before the step, and ϱ̃ as Ψ₁
  computes it (⊤ for every fault and for `ecalli`, which is not a terminator). -/
def InstrPost (P : Program) (i : Nat) (gas : UInt64) (φ : Regs) (μ : Memory)
    (s' : T.isa.State) : Prop :=
  let r := P.freeStep i φ μ
  match r.1 with
  | .cont => AtPvm T L s' r.2.1 gas (!isTerminator (P.zeta i)) r.2.2.1 r.2.2.2
  | .halt => AtExit T L s' ⟨.halt, 0, gas, false, r.2.2.1, r.2.2.2⟩
  | .panic => AtExit T L s' ⟨.panic, 0, gas, false, r.2.2.1, r.2.2.2⟩
  | ε => AtExit T L s'
      ⟨ε, i, gas, !(isTerminator (P.zeta i) && Program.Status.continuesOrHost ε), φ, μ⟩

/-! ## Core-level obligations -/

/-- From the no-charge entry of a valid index, the native code implements one gas-free step. -/
def InstrOK (p : ByteArray) (i : Nat) : Prop :=
  ∀ P, deblob p i = some P → ∀ s gas φ μ, AtPvm T L s i gas true φ μ →
    ∃ n, 0 < n ∧ Segment T L s n ∧ InstrPost T L P i gas φ μ (T.isa.run n s)

/-- From the charging entry of a valid index, the native code is jam-lean's gas stage
    (`Program.chargeGas` with ϱ̃ = ⊥, eq. (A.8)): subtract ϱ^Δ(𝔏(i)) and continue at the no-charge
    entry, or exit with ∞ at ı = i, gas, registers and memory unchanged, ϱ̃ = ⊥. -/
def ChargeOK (p : ByteArray) (i : Nat) : Prop :=
  ∀ P, deblob p i = some P → ∀ s gas φ μ, AtPvm T L s i gas false φ μ →
    ∃ n, 0 < n ∧ Segment T L s n ∧
      let g := P.chargeGas i gas false
      (g.1 = .cont → AtPvm T L (T.isa.run n s) i g.2.1 true φ μ) ∧
      (g.1 ≠ .cont → AtExit T L (T.isa.run n s) ⟨.oog, i, gas, false, φ, μ⟩)

/-- Where deblob fails (invalid blob, or ı not a valid instruction start), both entries lead to
    ☇ with ı = 0, ϱ̃ = ⊥ and everything else unchanged, as in `PVM.runFuel`. -/
def PanicEntryOK (p : ByteArray) (i : Nat) : Prop :=
  deblob p i = none → ∀ s gas ch φ μ, AtPvm T L s i gas ch φ μ →
    ∃ n, 0 < n ∧ Segment T L s n ∧
      AtExit T L (T.isa.run n s) ⟨.panic, 0, gas, false, φ, μ⟩

/-- The entry stub: from `Called` with index ı < 2^64 it reaches the entry for (ı, ϱ̃). Indices
    ≥ |𝐜| go to the panic stub through the layout's `entry`, so no index is special here. -/
def CallOK : Prop :=
  ∀ s (i gas : UInt64) ch φ μ, Called T L s i gas ch φ μ →
    ∃ n, 0 < n ∧ Segment T L s n ∧ AtPvm T L (T.isa.run n s) i.toNat gas ch φ μ

/-! ## The compiler's per-instruction context (interface between compiler and templates) -/

/-- The control-flow facts the compiler resolves at compile time for a static jump or branch at
    `i`: jam-lean's `sjump` for `jump` and `load_imm_jump`, `branch` with the condition taken for
    the conditional branches (it is (▸, b) exactly when b ∈ ϖ and ı + 1 + skip(ı) ∈ ϖ), and
    `sjump` to ı + 1 + skip(ı) for `fallthrough`. -/
def staticResolve (P : Program) (i : Nat) : Instr → Option (Status × Nat)
  | .oneOffset _ x => some (P.sjump i x)
  | .regImmOffset .loadImmJump _ _ y => some (P.sjump i y)
  | .regImmOffset _ _ _ y => some (P.branch i y true)
  | .twoRegOffset _ _ _ x => some (P.branch i x true)
  | .noArgs .fallthrough => some (P.sjump i (P.next i))
  | _ => none

/-- What the backend's `emitInstr` receives for the instruction at `i`. All addresses are
    absolute (the compiler resolves them in a second pass over fixed template sizes). -/
structure Ctx where
  i : Nat
  ins : Instr
  /-- ζ_i ∈ T -/
  term : Bool
  /-- the entry for (ı + 1 + skip(ı), ¬term): where ▸ continues -/
  contAddr : BitVec 64
  /-- for a static jump or branch: the charging entry of the target, or the panic stub when
      `staticResolve` says ☇ (the template then panics unconditionally) -/
  target : BitVec 64
  layout : Layout

/-- `a` is a 4-aligned address inside the code. -/
def Layout.InCode (a : BitVec 64) : Prop :=
  (a - L.codeBase).toNat < L.code.length ∧ (a - L.codeBase).toNat % 4 = 0

/-- The djump table has |𝐣| entries; entry k is the charging entry of 𝐣_k if 𝐣_k ∈ ϖ, else the
    panic stub. -/
def DjumpTableFor (panicStub : BitVec 64) (P : Program) : Prop :=
  L.djumpTable.length = P.jumpTable.size ∧
  ∀ k (h : k < L.djumpTable.length),
    L.djumpTable[k] =
      if P.isBlockStart (P.jumpTable.getD k 0) then L.entryC (P.jumpTable.getD k 0)
      else panicStub

/-- **CtxFor**: `c` is the right context for index `i` of `P` in layout `L`. The compiler child
    proves its contexts satisfy this (from `decode_spec`, `next_spec`, `is_terminator_spec`,
    `sjump_spec`, `branch_spec`); the template child assumes it. `panicStub` is the layout's
    panic entry. A resolved target that continues is never the panic stub; the no-charge entry,
    a terminator's continuation and every resolved target are 4-aligned code addresses; and the
    djump table is the one for `P`. -/
def CtxFor (panicStub : BitVec 64) (P : Program) (i : Nat) (c : Ctx) : Prop :=
  c.i = i ∧ c.layout = L ∧ P.decode i = some c.ins ∧ c.term = isTerminator (P.zeta i) ∧
  c.contAddr = L.entry (!c.term) (P.next i) ∧
  (∀ r, staticResolve P i c.ins = some r →
    c.target = (if r.1 = .cont then L.entryC r.2 else panicStub) ∧
    (r.1 = .cont → c.target ≠ panicStub) ∧ L.InCode c.target) ∧
  L.InCode (L.entryL i) ∧ (c.term = true → L.InCode c.contAddr) ∧
  DjumpTableFor L panicStub P

/-- `bs` occurs in the code at absolute address `a`, as whole 4-byte words at a 4-aligned code
    offset (every target's instructions are 4-byte words; this is what lets an ISA whose `CodeAt`
    is word-based prove `CodeSub`). -/
def Layout.CodeHas (a : BitVec 64) (bs : List (BitVec 8)) : Prop :=
  ∃ off, a = L.codeBase + BitVec.ofNat 64 off ∧ off % 4 = 0 ∧ bs.length % 4 = 0 ∧
    off + bs.length ≤ L.code.length ∧ (L.code.drop off).take bs.length = bs

/-! ## The backend and its per-target obligations -/

/-- A backend: the target's emit functions (the Aeneas translation of the Rust backend trait
    instance). `stubs L` is placed at `stubBase` and holds the exit stubs, the panic stub, the
    memory slow path and the entry stub; `panicStub L` and `callStub L` are addresses in it. -/
structure Backend where
  emitInstr : Ctx → List (BitVec 8)
  emitCharge : Layout → (i cost : Nat) → List (BitVec 8)
  stubs : Layout → List (BitVec 8)
  stubBase : Layout → BitVec 64
  panicStub : Layout → BitVec 64

/-- The stubs are installed (part of what `Fixed` gives once `LayoutSpec` holds). -/
def StubsAt (B : Backend) (s : T.isa.State) : Prop := T.isa.CodeAt s (B.stubBase L) (B.stubs L)

/-- **TemplateOK** (per target, per instruction form): for every context the compiler can
    produce, the emitted bytes placed at the no-charge entry implement one gas-free step.
    The layout facts (`CodeHas` of the template and of the stubs, `ExitOutsideCode`) let the
    proof show that no step before the last reaches `exitAddr`. -/
def TemplateOK (B : Backend) : Prop :=
  ∀ (L : Layout) P i c, CtxFor L (B.panicStub L) P i c →
    L.CodeHas (L.entryL i) (B.emitInstr c) → L.CodeHas (B.stubBase L) (B.stubs L) →
    ExitOutsideCode L → LayoutDisjoint L → L.InCode (B.stubBase L) → i < 2 ^ 32 →
    (c.term = false → c.contAddr = L.entryL i + BitVec.ofNat 64 (B.emitInstr c).length) →
    ∀ s gas φ μ, T.isa.CodeAt s (L.entryL i) (B.emitInstr c) → StubsAt T L B s →
      AtPvm T L s i gas true φ μ →
      ∃ n, 0 < n ∧ Segment T L s n ∧ InstrPost T L P i gas φ μ (T.isa.run n s)

/-- **ChargeTemplateOK**: the charge sequence for (i, cost) placed at the charging entry compares
    ϱ with `cost`, subtracts it, and continues at the no-charge entry of `i`, or exits with ∞.
    Stated with jam-lean's arithmetic: `cost` is a natural number below 2^64. -/
def ChargeTemplateOK (B : Backend) : Prop :=
  ∀ (L : Layout) (i cost : Nat), cost < 2 ^ 64 →
    L.CodeHas (L.entryC i) (B.emitCharge L i cost) → L.CodeHas (B.stubBase L) (B.stubs L) →
    ExitOutsideCode L → LayoutDisjoint L → L.InCode (B.stubBase L) → i < 2 ^ 32 →
    L.InCode (L.entryL i) → L.InCode (L.entryC i) →
    ∀ s gas φ μ, T.isa.CodeAt s (L.entryC i) (B.emitCharge L i cost) → StubsAt T L B s →
      AtPvm T L s i gas false φ μ →
      ∃ n, 0 < n ∧ Segment T L s n ∧
        (cost ≤ gas.toNat →
          AtPvm T L (T.isa.run n s) i (UInt64.ofNat (gas.toNat - cost)) true φ μ) ∧
        (gas.toNat < cost → AtExit T L (T.isa.run n s) ⟨.oog, i, gas, false, φ, μ⟩)

/-- **StubsOK**: the panic stub, entered as an entry, exits with ☇ (ı = 0, ϱ̃ = ⊥, nothing else
    changed); the entry stub reaches `AtPvm` (as `CallOK`). Exit stubs used inside templates
    are internal to the target and covered by `TemplateOK`. -/
def StubsOK (B : Backend) : Prop :=
  (∀ (L : Layout) s i gas ch φ μ, L.CodeHas (B.stubBase L) (B.stubs L) → ExitOutsideCode L →
      LayoutDisjoint L → L.InCode (B.stubBase L) → StubsAt T L B s → L.entry ch i = B.panicStub L →
      AtPvm T L s i gas ch φ μ →
      ∃ n, 0 < n ∧ Segment T L s n ∧ AtExit T L (T.isa.run n s) ⟨.panic, 0, gas, false, φ, μ⟩) ∧
  (∀ (L : Layout), L.callAddr = B.stubBase L → L.CodeHas (B.stubBase L) (B.stubs L) →
      ExitOutsideCode L → LayoutDisjoint L → L.InCode (B.stubBase L) → CallOK T L)

/-! ## The compiler's obligation -/

/-- **LayoutSpec**: the module compiled from blob `p` and placed as `L` is laid out as the core
    proof needs. The compiler child proves `compile p = ok m → LayoutSpec B p (place m bases)`.

* the stubs are at `stubBase`, a 4-aligned code address, and the entry stub is `callAddr`;
* an index where deblob fails has both entries at the panic stub;
* a valid index `i` has the backend's template for its context at `entryL i`, and the charge
  sequence for ϱ^Δ(𝔏(i)) at `entryC i` (a 4-aligned code address), with ϱ^Δ(𝔏(i)) < 2^64 (from `block_cost_spec`'s `U64`)
  and i < 2^32 (|𝐜| ≤ 2^25 for a blob that parses);
* the djump table has |𝐣| entries; entry k is `entryC 𝐣_k` if 𝐣_k ∈ ϖ, else the panic stub;
* entries of distinct valid indices, and the two entries of one index, are distinct
  (so `AtPvm` determines (ı, ϱ̃) on valid indices);
* the return address is outside the code (`ExitOutsideCode`), and the regions are disjoint
  (`LayoutDisjoint`, from the runtime's checked bases);
* after a non-terminator, its continuation is the next byte (templates are contiguous; for a valid
  blob, a non-terminator's next index is always a valid start). -/
def LayoutSpec (B : Backend) (p : ByteArray) : Prop :=
  L.CodeHas (B.stubBase L) (B.stubs L) ∧ L.InCode (B.stubBase L) ∧ L.callAddr = B.stubBase L ∧
  (∀ i, deblob p i = none → L.entryL i = B.panicStub L ∧ L.entryC i = B.panicStub L) ∧
  (∀ i P, deblob p i = some P →
    (∃ c, CtxFor L (B.panicStub L) P i c ∧ L.CodeHas (L.entryL i) (B.emitInstr c) ∧
      (c.term = false → c.contAddr = L.entryL i + BitVec.ofNat 64 (B.emitInstr c).length)) ∧
    L.CodeHas (L.entryC i) (B.emitCharge L i (P.blockCost (P.blockStartOf i))) ∧
    L.InCode (L.entryC i) ∧ P.blockCost (P.blockStartOf i) < 2 ^ 64 ∧ i < 2 ^ 32) ∧
  (∀ P, Blob.parse? p = some P → P.vBlob = true →
    L.djumpTable.length = P.jumpTable.size ∧
    ∀ k (h : k < L.djumpTable.length),
      L.djumpTable[k] =
        if P.isBlockStart (P.jumpTable.getD k 0) then L.entryC (P.jumpTable.getD k 0)
        else B.panicStub L) ∧
  (∀ i j P Q, deblob p i = some P → deblob p j = some Q →
    (L.entryL i = L.entryL j → i = j) ∧ (L.entryC i = L.entryC j → i = j) ∧
    L.entryL i ≠ L.entryC j) ∧
  ExitOutsideCode L ∧ LayoutDisjoint L

end RecompilerCore
