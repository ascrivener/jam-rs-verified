import Refines.JamBlock.Assembly
import Spec.StateInv.Def

/-! # Discharging `import_block_with_spec_run`'s run-level hypotheses from the chain invariant

Each lemma derives one run-level hypothesis of `Refines.JamBlock.Assembly.import_block_with_spec_run`
from jam-lean's `Spec.StateInv.StateInv` and `ParamsOK`:
* `readyBound_of_inv` (ω, S4), `reportsBound_of_inv` (**R**, from S1 through disputes and assurances),
  `alwaysAcc_lt_of_inv` (R-c);
* `prepFits_of_inv` (ξ from S4b, ω from S4, **R** and its dependency counts from S1), which also takes
  $\mathsf{J} < 2^{32}$. -/

namespace Refines.JamBlock.Discharge

open JAM Spec.BlockImport Spec.StateInv

theorem readyBound_of_inv {P : Params} {c : Crypto} {chain : Chain} {σ : State} {B : Block}
    (hI : StateInv P σ) :
    ∀ p, throughGuarantees P c chain σ B = .ok p → Spec.AccTop.ReadyBound P (accPreOf σ p) :=
  fun _ _ => (readyBound_accView_iff P σ _ rfl).2 hI.ready

theorem reportsBound_of_inv {P : Params} {c : Crypto} {chain : Chain} {σ : State} {B : Block}
    (hI : StateInv P σ) :
    ∀ p, throughGuarantees P c chain σ B = .ok p → Spec.AccTop.ReportsBound P p.avail := by
  intro p hp
  obtain ⟨h1, h2⟩ := Spec.BlockImportAssembly.throughGuarantees_avail hp hI.rho
  exact ⟨h1, fun r hr => (h2 r hr).1⟩

theorem alwaysAcc_lt_of_inv {P : Params} {σ : State} (hI : StateInv P σ) : σ.alwaysAcc.size < 2 ^ 32 :=
  Nat.lt_of_le_of_lt hI.alwaysAccSize (by unfold aaMax; decide)

theorem sum_le_mul {α : Type} (f : α → Nat) (k : Nat) :
    ∀ l : List α, (∀ x ∈ l, f x ≤ k) → (l.map f).sum ≤ l.length * k
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := sum_le_mul f k xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [Nat.succ_mul]; omega

theorem prepFits_of_inv {P : Params} {c : Crypto} {chain : Chain} {σ : State} {B : Block}
    (hI : StateInv P σ) (hP : ParamsOK P) (hJ : P.maxReportDeps < 2 ^ 32) :
    ∀ p, throughGuarantees P c chain σ B = .ok p → Assembly.PrepFits (accPreOf σ p) p.avail := by
  intro p hp
  obtain ⟨hl, hok⟩ := Spec.BlockImportAssembly.throughGuarantees_avail hp hI.rho
  have hd := hP.digests
  have hi := hP.items_pos
  -- C·(E+1) < 2^32, so C < 2^32 and E < 2^32
  have hCE : P.coreCount * (P.epochLen + 1) < 2 ^ 32 := by
    have : P.coreCount * (P.epochLen + 1) ≤ P.maxPackageItems * P.coreCount * (P.epochLen + 1) := by
      rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hi
    omega
  have hm : P.epochLen * (P.coreCount * (P.epochLen + 1)) ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := by
    rcases Nat.eq_zero_or_pos P.coreCount with h0 | h0
    · simp [h0]
    · have : P.epochLen + 1 ≤ P.coreCount * (P.epochLen + 1) := Nat.le_mul_of_pos_left _ h0
      exact Nat.mul_le_mul (by omega) (by omega)
  -- ξ: E entries of size ≤ C·(E+1)
  have hξ : ((accPreOf σ p).accumulated.map (·.size)).sum ≤ P.epochLen * (P.coreCount * (P.epochLen + 1)) := by
    have := sum_le_mul (fun x : OctetSet => x.size) _ σ.accumulated hI.accumulated.2
    rw [hI.accumulated.1] at this
    exact this
  -- ω: E queues of length ≤ C
  have hω : ((accPreOf σ p).ready.map (·.length)).sum ≤ P.epochLen * P.coreCount := by
    have hr := hI.ready
    simp only [Spec.AccTop.ReadyBound, accView] at hr
    have := sum_le_mul (fun q : List ReadyEntry => q.length) P.coreCount σ.ready (fun q hq => (hr.2 q hq).1)
    rw [hr.1] at this
    exact this
  have hm2 : P.epochLen * P.coreCount + P.coreCount = P.coreCount * (P.epochLen + 1) := by
    rw [Nat.mul_succ, Nat.mul_comm]
  refine ⟨by omega, ?_, by omega⟩
  intro r hr
  have := (hok r hr).2
  omega

end Refines.JamBlock.Discharge
