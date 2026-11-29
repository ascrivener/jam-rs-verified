import RecompilerCore.Obligations

/-!
# The core theorem and the final shapes (docs/recompiler-core.md §3)

All statements are `def … : Prop`. Nothing is proved here.

1. `CoreSimulation`: from any state representing (ı, ϱ, ϱ̃, φ, μ), the model reaches the exit,
   first arrival, writes confined, in a state representing `PVM.psi p ı ϱ ϱ̃ φ μ`.
2. `core_simulation`: the core-level obligations at every index imply `CoreSimulation`. The core
   child proves this once, for every target, by well-founded induction on jam-lean's
   `runMeasure`.
3. `core_obligations_of_backend`: `LayoutSpec` plus the per-target obligations imply the
   core-level ones.
4. `compile_correct`: the end-to-end shape for one target, given the Aeneas translation of the
   compiler.
5. `psiH_native_correct`: the Ψ_H shape, for the Rust host loop driving the native module.
-/

namespace RecompilerCore

open PVM

variable (T : Target) (L : Layout)

/-- **The simulation property** of a placed module for blob `p`. -/
def CoreSimulation (p : ByteArray) : Prop :=
  ∀ s i gas ch φ μ, AtPvm T L s i gas ch φ μ →
    ∃ n, Segment T L s n ∧ AtExit T L (T.isa.run n s) (psi p i gas ch φ μ)

/-- **The core theorem** (target-neutral). Hypotheses: the target's register map is a projection
    and the layout's regions are disjoint; every index meets the core-level obligations.
    Proof plan (docs §3.2): induction on `runMeasure p i gas ch`; at each step unfold `psi` once
    (`Spec.Pvm.psi_eq`), split Ψ₁ into the gas stage and `freeStep` (new `Spec.Pvm.step_split`),
    use `ChargeOK` when ϱ̃ = ⊥, then `InstrOK`; `Spec.Pvm.step_measure_lt` gives the decrease;
    segments compose. -/
def core_simulation (p : ByteArray) : Prop :=
  T.WellFormed → LayoutDisjoint L →
  (∀ i, ChargeOK T L p i ∧ InstrOK T L p i ∧ PanicEntryOK T L p i) →
  CoreSimulation T L p

/-- From the entry stub: the same, for a native call. -/
def CallSimulation (p : ByteArray) : Prop :=
  ∀ s (i gas : UInt64) ch φ μ, Called T L s i gas ch φ μ →
    ∃ n, Segment T L s n ∧ AtExit T L (T.isa.run n s) (psi p i.toNat gas ch φ μ)

/-- The compiler's layout plus the per-target obligations give the core-level obligations.
    Needs the ISA law that installed code contains its sub-ranges (`CodeSub`). -/
def CodeSub : Prop :=
  ∀ s (L : Layout) a bs, T.isa.CodeAt s L.codeBase L.code → L.CodeHas a bs → T.isa.CodeAt s a bs

def core_obligations_of_backend (B : Backend) (p : ByteArray) : Prop :=
  CodeSub T → LayoutSpec L B p → TemplateOK T B → ChargeTemplateOK T B → StubsOK T B →
  (∀ i, ChargeOK T L p i ∧ InstrOK T L p i ∧ PanicEntryOK T L p i) ∧ CallOK T L

/-! ## The end-to-end shape for one target -/

/-- The compiler's Lean-level face: a module (code, entry offsets, djump table) from a blob,
    and its placement at runtime-chosen bases. In the real statement `compile` is the Aeneas
    translation of the Rust `compile::<Arm64>` returning `Result`, and `place` is the proved
    runtime constructor that checks `LayoutDisjoint`. -/
structure Compiler where
  Module : Type
  compile : ByteArray → Option Module
  Bases : Type
  place : Module → Bases → Option Layout

/-- **compile_correct.** For every blob `p` (not only those deblob accepts: rejected blobs compile
    to a module whose every entry panics, as Ψ does), the compiled module, placed at any bases the
    runtime's checked constructor accepts and installed in a state satisfying `Called`, runs to
    its first return in a state related to jam-lean's Ψ result. Also: `compile` never fails
    (`compile_total`). -/
def compile_correct (C : Compiler) : Prop :=
  T.WellFormed ∧
  ∀ p m bases L, C.compile p = some m → C.place m bases = some L → CallSimulation T L p

def compile_total (C : Compiler) : Prop := ∀ p, ∃ m, C.compile p = some m

/-! ## Ψ_H: the host loop around the native module -/

/-- The trusted boundary, as a hypothesis on an opaque function (docs §4, H6): one native call
    from a context representing (ı, ϱ, ϱ̃, φ, μ) returns, at the model's first arrival at the
    return address, the state the ISA model reaches. `NativeCall` is the claim that the CPU, the
    OS and the trampoline behave as the model; it is satisfiable by `runNative := model run to
    first exit`, which terminates by `CallSimulation`. -/
def NativeCall (L : Layout) (runNative : T.isa.State → T.isa.State) : Prop :=
  ∀ s, (∃ n, T.isa.pc (T.isa.run n s) = L.exitAddr) →
    ∃ n, (∀ k, k < n → T.isa.pc (T.isa.run k s) ≠ L.exitAddr) ∧ runNative s = T.isa.run n s

/-- The Ψ_H shape. `hostLoop` stands for the Aeneas translation of the Rust loop
    (`psi_h_native`, a sibling of today's `psi_h`): it writes (ı, ϱ, ϱ̃, φ) to the context block,
    calls `runNative`, reads the exit, calls the handler on ħ and re-enters at
    ı + 1 + skip(ı) with ϱ̃ kept. Its result equals jam-lean's Ψ*_H for every handler that refines a
    jam-lean handler `f` over the native memory (`HostRefinesNative`, the native-memory analogue
    of today's `Bridge.Pvm.HostRefines`) and never adds gas. The memory in the result is compared
    with `Equiv32`. -/
def psiH_native_correct {X : Type}
    (hostLoop : ByteArray → (T.isa.State → T.isa.State) → T.isa.State → UInt64 → UInt64 → Bool →
      Regs → Memory → X → HostRunResult X)
    (HostRefinesNative : HostFn X → Prop) (C : Compiler) : Prop :=
  ∀ p m bases L (f : HostFn X) runNative s0 (i gas : UInt64) ch φ μ x,
    C.compile p = some m → C.place m bases = some L →
    NativeCall T L runNative → HostRefinesNative f → f.GasNonIncreasing →
    Fixed T L s0 →
    let r := hostLoop p runNative s0 i gas ch φ μ x
    let q := psiHStar p i.toNat gas ch φ μ f x
    r.status = q.status ∧ r.pc = q.pc ∧ r.gas = q.gas ∧ r.charged = q.charged ∧
    r.regs = q.regs ∧ Equiv32 r.mem q.mem ∧ r.ctx = q.ctx

end RecompilerCore
