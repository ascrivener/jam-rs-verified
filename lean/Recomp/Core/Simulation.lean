import Recomp.Core.Core
import Spec.Recomp.Step

/-!
# The core simulation theorem (docs/recompiler-core.md §3.1–3.2)

`core_simulation`: if every index of blob `p` meets the core-level obligations (`ChargeOK`,
`InstrOK`, `PanicEntryOK`) for a placed module `L` on target `T`, then from every machine state
related to (ı, ϱ, ϱ̃, φ, μ) the model reaches its return address, first arrival, writes confined,
in a state related to jam-lean's `PVM.psi p ı ϱ ϱ̃ φ μ`.

The proof is a well-founded induction on jam-lean's `runMeasure`. It uses jam-lean only through
`Spec.Pvm.psi_eq`, `Spec.Pvm.step_measure_lt` and `Spec.Recomp.step_of_cont`/`step_of_ne_cont`.
-/

namespace RecompilerCore

open PVM

/-! ## Runs and segments -/

theorem Isa.run_add (M : Isa) (m n : Nat) (s : M.State) :
    M.run (m + n) s = M.run n (M.run m s) := by
  induction m generalizing s with
  | zero => simp [Isa.run]
  | succ m ih => rw [Nat.succ_add]; exact ih _

variable {T : Target} {L : Layout}

theorem Segment.zero (s : T.isa.State) : Segment T L s 0 :=
  ⟨fun _ hk => absurd hk (Nat.not_lt_zero _), fun k hk a _ => by
    rw [Nat.le_zero.mp hk]; rfl⟩

/-- Segments compose. -/
theorem Segment.trans {s : T.isa.State} {m n : Nat} (h1 : Segment T L s m)
    (h2 : Segment T L (T.isa.run m s) n) : Segment T L s (m + n) := by
  refine ⟨fun k hk => ?_, fun k hk a ha => ?_⟩
  · by_cases hkm : k < m
    · exact h1.1 k hkm
    · have hk' : k = m + (k - m) := by omega
      rw [hk', Isa.run_add]
      exact h2.1 _ (by omega)
  · by_cases hkm : k ≤ m
    · exact h1.2 k hkm a ha
    · have hk' : k = m + (k - m) := by omega
      rw [hk', Isa.run_add, h2.2 _ (by omega) a ha]
      exact h1.2 m (Nat.le_refl _) a ha

/-! ## The induction -/

/-- What the induction proves at one PVM state. -/
private def Goal (T : Target) (L : Layout) (p : ByteArray) (i : Nat) (gas : UInt64) (ch : Bool)
    (φ : Regs) (μ : Memory) : Prop :=
  ∀ s, AtPvm T L s i gas ch φ μ →
    ∃ n, Segment T L s n ∧ AtExit T L (T.isa.run n s) (psi p i gas ch φ μ)

/-- One step from the no-charge entry, after a continuing gas stage, given the claim for every
    state of smaller measure. -/
private theorem step_charged {p : ByteArray} {P : Program} {i : Nat} {gas : UInt64} {ch : Bool}
    {φ : Regs} {μ : Memory} (hP : deblob p i = some P) (hg : (P.chargeGas i gas ch).1 = .cont)
    (hI : InstrOK T L p i)
    (IH : ∀ i' gas' ch' φ' μ', runMeasure p i' gas' ch' < runMeasure p i gas ch →
      Goal T L p i' gas' ch' φ' μ')
    (s : T.isa.State) (hs : AtPvm T L s i (P.chargeGas i gas ch).2.1 true φ μ) :
    ∃ n, Segment T L s n ∧ AtExit T L (T.isa.run n s) (psi p i gas ch φ μ) := by
  obtain ⟨n, -, hseg, hpost⟩ := hI P hP s _ φ μ hs
  have hstep := Spec.Recomp.step_of_cont P i gas ch φ μ hg
  have hlt := fun hc => Spec.Pvm.step_measure_lt P i φ μ p gas ch hP hc
  rw [Spec.Pvm.psi_eq, hP]
  dsimp only
  rw [hstep] at hlt ⊢
  unfold InstrPost at hpost
  generalize P.freeStep i φ μ = f at hpost hlt ⊢
  obtain ⟨ε, i', φ', μ'⟩ := f
  cases ε <;> dsimp only at hpost hlt ⊢
  case cont =>
    simp only [Spec.Pvm.continuesOrHost_eq, Bool.and_true] at hlt ⊢
    obtain ⟨n', hseg', hexit⟩ := IH _ _ _ _ _ (hlt trivial) _ hpost
    exact ⟨n + n', hseg.trans hseg', by rw [Isa.run_add]; exact hexit⟩
  all_goals exact ⟨n, hseg, hpost⟩

/-- **The core theorem.** -/
theorem core_simulation_holds (p : ByteArray)
    (hob : ∀ i, ChargeOK T L p i ∧ InstrOK T L p i ∧ PanicEntryOK T L p i) :
    CoreSimulation T L p := by
  suffices h : ∀ N i gas ch φ μ, runMeasure p i gas ch < N → Goal T L p i gas ch φ μ from
    fun s i gas ch φ μ hs => h _ i gas ch φ μ (Nat.lt_succ_self _) s hs
  intro N
  induction N with
  | zero => intro _ _ _ _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ N ih =>
    intro i gas ch φ μ hN s hs
    have IH : ∀ i' gas' ch' φ' μ', runMeasure p i' gas' ch' < runMeasure p i gas ch →
        Goal T L p i' gas' ch' φ' μ' := fun i' gas' ch' φ' μ' hlt =>
      ih i' gas' ch' φ' μ' (by omega)
    obtain ⟨hC, hI, hX⟩ := hob i
    cases hP : deblob p i with
    | none =>
      obtain ⟨n, -, hseg, hexit⟩ := hX hP s gas ch φ μ hs
      refine ⟨n, hseg, ?_⟩
      rw [Spec.Pvm.psi_eq, hP]
      exact hexit
    | some P =>
      cases ch with
      | true =>
        have hg : (P.chargeGas i gas true).1 = .cont := by
          rw [Spec.Pvm.GasCharge.chargeGas_eq]; rfl
        have hgas : (P.chargeGas i gas true).2.1 = gas := by
          rw [Spec.Pvm.GasCharge.chargeGas_eq]; rfl
        exact step_charged hP hg hI IH s (hgas ▸ hs)
      | false =>
        obtain ⟨n, -, hseg, hcont, hoog⟩ := hC P hP s gas φ μ hs
        by_cases hg : (P.chargeGas i gas false).1 = .cont
        · obtain ⟨n', hseg', hexit⟩ := step_charged hP hg hI IH _ (hcont hg)
          exact ⟨n + n', hseg.trans hseg', by rw [Isa.run_add]; exact hexit⟩
        · refine ⟨n, hseg, ?_⟩
          rw [Spec.Pvm.psi_eq, hP]
          dsimp only
          rw [Spec.Recomp.step_of_ne_cont P i gas false φ μ hg]
          exact hoog hg

end RecompilerCore
