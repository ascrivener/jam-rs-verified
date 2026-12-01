import Spec.AccCap
import Spec.JamAccumulate.RunOut

/-! # The outputs of $\Delta_+$'s completed rounds, bounded

Run-wide versions of `Spec.AccCap.accSeq_out_len` and the transfer count of `Spec.AccGas.accSeq_gas`:
they bound `Spec.Acc.runOut`, the yields, gas uses and processed transfers of the rounds that complete,
whether or not a later round fails. From a budget $g$ covering the pending transfers and the free gas,
with $|\mathbf{t}| + \lfloor g/575 \rfloor \le K$, the processed transfers number at most $K$
(`runOut_xfers_le`), and the yields and gas uses each at most the reports' digests, plus the free-gas
services, plus $K$ (`runOut_le`). Each round keeps the $K$ budget: it splits $\mathbf{t}$ into the
transfers it processes and those it queues, and each transfer it creates costs at least 575 gas
(`accPar_xfers_le`), so $|\mathbf{t}^*| + \lfloor g'/575 \rfloor \le \lfloor g/575 \rfloor$. -/

namespace Spec.AccCap

open JAM Spec.Acc Spec.AccGas

variable (params : Params) (entropy : List UInt8) (slot : Nat)

/-- One completed round keeps the invariant and the $K$ budget, less the transfers it processed. -/
private theorem round_step (g : Int) (t : List DeferredTransfer) (r : List WorkReport) (e : PartialState)
    (f : Std.ExtTreeMap Nat Nat) (K : Nat) (i : Nat) (tB tQ : List DeferredTransfer) (n : Nat)
    (hrs : roundSplit g t r e f = (i, tB, tQ, n))
    (hinv : ((tgas t + f.values.sum : Nat) : Int) ≤ g) (hK : t.length + g.toNat / 575 ≤ K)
    {eS : PartialState} {tS : List DeferredTransfer} {bS uS}
    (hpar : accPar params entropy slot e tB (r.take i) f = .ok (eS, tS, bS, uS)) :
    ((tgas (tQ ++ tS) + (∅ : Std.ExtTreeMap Nat Nat).values.sum : Nat) : Int) ≤
        g + ((tS.map (·.gas)).sum : Nat) - ((uS.map (·.2)).sum : Nat) ∧
      (tQ ++ tS).length + (g + ((tS.map (·.gas)).sum : Nat) - ((uS.map (·.2)).sum : Nat)).toNat / 575 ≤
        K - tB.length ∧
      tB.length ≤ K := by
  have hR := roundGasOK_of params entropy slot (psiAGasOK_holds params entropy slot)
  obtain ⟨hfit, hpg, hpl⟩ := roundSplit_gas g t r e f i tB tQ n hrs hinv
  obtain ⟨hX, hU⟩ := accPar_xfers_le params entropy slot hR e tB (r.take i) f hpar
  simp only [] at hX hU
  have eS' : (tS.map (·.gas)).sum = tgas tS := rfl
  rw [eS']
  have ht : tgas (tQ ++ tS) = tgas tQ + tgas tS := by simp [tgas]
  rw [ht, values_sum_empty, List.length_append]
  refine ⟨by push_cast at hfit ⊢; omega, ?_, by omega⟩
  omega

/-- **The processed transfers of $\Delta_+$'s completed rounds** number at most $K$. -/
theorem runOut_xfers_le :
    ∀ (fuel : Nat) (g : Int) (t : List DeferredTransfer) (r : List WorkReport) (e : PartialState)
      (f : Std.ExtTreeMap Nat Nat) (K : Nat),
      ((tgas t + f.values.sum : Nat) : Int) ≤ g → t.length + g.toNat / 575 ≤ K →
      (runOut params entropy slot fuel g t r e f).2.2 ≤ K := by
  intro fuel
  induction fuel with
  | zero => intro g t r e f K _ _; simp [runOut]
  | succ fuel ih =>
    intro g t r e f K hinv hK
    simp only [runOut]
    generalize hrs : roundSplit g t r e f = q
    obtain ⟨i, tB, tQ, n⟩ := q
    simp only []
    split
    · simp
    · cases hpar : accPar params entropy slot e tB (r.take i) f with
      | error err => simp
      | ok x =>
        obtain ⟨eS, tS, bS, uS⟩ := x
        obtain ⟨hinv', hK', hB⟩ := round_step params entropy slot g t r e f K i tB tQ n hrs hinv hK hpar
        have := ih _ (tQ ++ tS) (r.drop i) eS ∅ (K - tB.length) hinv' hK'
        simp only []
        omega

/-- **The yields and gas uses of $\Delta_+$'s completed rounds** each number at most the reports'
    digests, plus the free-gas services, plus $K$. -/
theorem runOut_le :
    ∀ (fuel : Nat) (g : Int) (t : List DeferredTransfer) (r : List WorkReport) (e : PartialState)
      (f : Std.ExtTreeMap Nat Nat) (K : Nat),
      ((tgas t + f.values.sum : Nat) : Int) ≤ g → t.length + g.toNat / 575 ≤ K →
      (runOut params entropy slot fuel g t r e f).1 ≤ digcount r + f.size + K ∧
        (runOut params entropy slot fuel g t r e f).2.1 ≤ digcount r + f.size + K := by
  intro fuel
  induction fuel with
  | zero => intro g t r e f K _ _; simp [runOut]
  | succ fuel ih =>
    intro g t r e f K hinv hK
    simp only [runOut]
    generalize hrs : roundSplit g t r e f = q
    obtain ⟨i, tB, tQ, n⟩ := q
    simp only []
    split
    · simp
    · cases hpar : accPar params entropy slot e tB (r.take i) f with
      | error err => simp
      | ok x =>
        obtain ⟨eS, tS, bS, uS⟩ := x
        obtain ⟨hinv', hK', hB⟩ := round_step params entropy slot g t r e f K i tB tQ n hrs hinv hK hpar
        obtain ⟨ih1, ih2⟩ := ih _ (tQ ++ tS) (r.drop i) eS ∅ (K - tB.length) hinv' hK'
        obtain ⟨hb, hu⟩ := accPar_out_len params entropy slot e tB (r.take i) f hpar
        have hss := ssOf_length_le tB (r.take i) f
        have hdc := digcount_take_drop r i
        have h0 : (∅ : Std.ExtTreeMap Nat Nat).size = 0 := Std.ExtTreeMap.size_empty
        rw [h0] at ih1 ih2
        simp only [] at hb hu ⊢
        constructor <;> omega

end Spec.AccCap
