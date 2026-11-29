import Recomp.Core.Simulation
import Recomp.Core.Determinacy

/-!
# From a backend to the core obligations, and the end-to-end composition
(docs/recompiler-core.md §3.3–3.4)

* `obligations_of_backend`: the compiler's `LayoutSpec` plus the per-target `TemplateOK`,
  `ChargeTemplateOK` and `StubsOK` (and the ISA law `CodeSub`) give the core-level obligations.
* `call_simulation`: `CallOK` and `CoreSimulation` give the simulation from the entry stub.
* `compile_correct_of_backend`: everything a target and the compiler must supply, composed into
  `compile_correct`. What remains for a target is exactly its hypotheses.
-/

namespace RecompilerCore

open PVM

variable {T : Target} {L : Layout}

theorem obligations_of_backend (B : Backend) (p : ByteArray) (hsub : CodeSub T)
    (hL : LayoutSpec L B p) (hT : TemplateOK T B) (hCh : ChargeTemplateOK T B)
    (hS : StubsOK T B) :
    (∀ i, ChargeOK T L p i ∧ InstrOK T L p i ∧ PanicEntryOK T L p i) ∧ CallOK T L := by
  obtain ⟨hstubs, hsb, hcall, hinv, hvalid, -, -, hexit, hdisj⟩ := hL
  have stubsAt : ∀ s, Fixed T L s → StubsAt T L B s := fun s hF => hsub s L _ _ hF.1 hstubs
  refine ⟨fun i => ⟨?_, ?_, ?_⟩, hS.2 L hcall hstubs hexit hdisj hsb⟩
  · -- the gas stage
    intro P hP s gas φ μ hs
    obtain ⟨⟨c, hc, -, -⟩, hcharge, hinC, hlt, hi32⟩ := hvalid i P hP
    have hin : L.InCode (L.entryL i) := hc.2.2.2.2.2.2.1
    obtain ⟨n, hn, hseg, h1, h2⟩ :=
      hCh L i _ hlt hcharge hstubs hexit hdisj hsb hi32 hin hinC s gas φ μ (hsub s L _ _ hs.1.1 hcharge) (stubsAt s hs.1) hs
    refine ⟨n, hn, hseg, ?_⟩
    dsimp only
    rw [Spec.Pvm.GasCharge.chargeGas_eq]
    simp only [Bool.false_eq_true, ↓reduceIte, ge_iff_le]
    by_cases hle : P.blockCost (P.blockStartOf i) ≤ gas.toNat
    · simp only [hle, ↓reduceIte]
      exact ⟨fun _ => h1 hle, fun h => absurd rfl h⟩
    · simp only [hle, ↓reduceIte, reduceCtorEq, false_implies, true_and]
      exact fun _ => h2 (by omega)
  · -- one instruction
    intro P hP s gas φ μ hs
    obtain ⟨⟨c, hc, hcode, hcont⟩, -, -, -, hi32⟩ := hvalid i P hP
    exact hT L P i c hc hcode hstubs hexit hdisj hsb hi32 hcont s gas φ μ (hsub s L _ _ hs.1.1 hcode) (stubsAt s hs.1) hs
  · -- deblob fails
    intro hP s gas ch φ μ hs
    obtain ⟨hl, hc⟩ := hinv i hP
    refine hS.1 L s i gas ch φ μ hstubs hexit hdisj hsb (stubsAt s hs.1) ?_ hs
    cases ch <;> simp [Layout.entry, hl, hc]

/-- From the entry stub. -/
theorem call_simulation (p : ByteArray) (hcall : CallOK T L) (hsim : CoreSimulation T L p) :
    CallSimulation T L p := by
  intro s i gas ch φ μ hs
  obtain ⟨n, -, hseg, hat⟩ := hcall s i gas ch φ μ hs
  obtain ⟨n', hseg', hexit⟩ := hsim _ _ _ _ _ _ hat
  exact ⟨n + n', hseg.trans hseg', by rw [Isa.run_add]; exact hexit⟩

/-- The statement `core_simulation` of `Recomp/Core/Core.lean` holds (with fewer hypotheses than
    it allows: well-formedness and disjointness are not needed by the induction). -/
theorem core_simulation_spec (p : ByteArray) : core_simulation T L p :=
  fun _ _ hob => core_simulation_holds p hob

/-- The statement `core_obligations_of_backend` of `Recomp/Core/Core.lean` holds. -/
theorem core_obligations_of_backend_spec (B : Backend) (p : ByteArray) :
    core_obligations_of_backend T L B p :=
  fun hsub hL hT hCh hS => obligations_of_backend B p hsub hL hT hCh hS

/-- **The composition for one target.** If the target's register map is a projection, its ISA
    satisfies `CodeSub`, its backend meets `TemplateOK`, `ChargeTemplateOK` and `StubsOK`, and
    every module the compiler returns and the runtime places is laid out per `LayoutSpec`, then
    `compile_correct` holds. The per-target and compiler pieces discharge these hypotheses. -/
theorem compile_correct_of_backend (C : Compiler) (B : Backend) (hWF : T.WellFormed)
    (hsub : CodeSub T) (hT : TemplateOK T B) (hCh : ChargeTemplateOK T B) (hS : StubsOK T B)
    (hlay : ∀ p m bases L, C.compile p = some m → C.place m bases = some L → LayoutSpec L B p) :
    compile_correct T C := by
  refine ⟨hWF, fun p m bases L hc hpl => ?_⟩
  obtain ⟨hob, hcall⟩ := obligations_of_backend B p hsub (hlay p m bases L hc hpl) hT hCh hS
  exact call_simulation p hcall (core_simulation_holds p hob)

end RecompilerCore
