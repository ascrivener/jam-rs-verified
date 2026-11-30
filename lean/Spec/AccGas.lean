import Spec.AccumulateTop

/-! # Gas accounting of $\Delta_+$: transfers and gas use are bounded by the block's gas

`transfer` charges $\Omega_T + l$ (575 plus the transfer's gas $l$) and $\Delta_+$ hands $l$ to the
recipient as budget in a later round, so gas circulates: a service's total gas use over the block is
**not** bounded by $g$. What holds is that every transfer dissipates at least 575 of the budget.
Starting from a budget $g$ that covers the pending transfers and the free gas, $\Delta_+$ creates
$c$ transfers with $575c \le g$, processes at most $|\mathbf{t}| + c$ of them, and uses at most
$g + g \cdot c$ gas in all (`accSeq_gas`).

The per-round fact `RoundGasOK` (one $\Delta_*$ uses at most the gas it hands out, and pays
$575 + l$ for each transfer it creates) is a hypothesis here, to be derived from the corresponding
facts about $\Psi_A$. -/

namespace Spec.AccGas

open JAM

/-- The gas of a list of transfers. -/
def tgas (t : List DeferredTransfer) : Nat := (t.map (·.gas)).sum

/-- What creating these transfers costs: $\sum (\Omega_T + l)$. -/
def xferCost (t : List DeferredTransfer) : Nat := (t.map fun x => Constants.CgasT + x.gas).sum

theorem xferCost_eq (t : List DeferredTransfer) : xferCost t = 575 * t.length + tgas t := by
  induction t with
  | nil => simp [xferCost, tgas]
  | cons a t ih =>
    simp only [xferCost, tgas, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    simp only [Constants.CgasT] at ih ⊢
    rw [ih]; rw [Nat.mul_succ]; omega

/-- The gas limits of the digests of a list of reports. -/
def dgas (r : List WorkReport) : Nat := (r.flatMap fun w => w.digests.map (·.gasLimit)).sum

theorem partitionXfers_gas (s : List Nat) (d : Accounts) (t : List DeferredTransfer) (i : List Nat) :
    tgas (partitionXfers s d t i).1 + tgas (partitionXfers s d t i).2 = tgas t ∧
      (partitionXfers s d t i).1.length + (partitionXfers s d t i).2.length = t.length := by
  induction t generalizing i with
  | nil => simp [partitionXfers, tgas]
  | cons x ts ih =>
    rw [partitionXfers]
    split
    · rename_i bang wait hp
      generalize hi : partitionXfers s d ts _ = pp at hp
      obtain ⟨h1, h2⟩ := ih _
      rw [hi, hp] at h1 h2
      split <;> simp only [tgas, List.map_cons, List.sum_cons, List.length_cons] at h1 h2 ⊢ <;>
        constructor <;> omega

theorem getLastD_filter (l : List Nat) (p : Nat → Bool) (h0 : p 0 = true) (hm : 0 ∈ l) :
    p ((l.filter p).getLast?.getD 0) = true := by
  cases hl : (l.filter p).getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff] at hl
    have : 0 ∈ l.filter p := List.mem_filter.mpr ⟨hm, h0⟩
    rw [hl] at this; cases this
  | some x =>
    exact (List.mem_filter.mp (List.mem_of_getLast? hl)).2

/-- What `roundSplit` guarantees: the chosen reports fit with the transfers and free gas, and the
    transfers are partitioned. -/
theorem roundSplit_gas (g : Int) (t : List DeferredTransfer) (r : List WorkReport) (e : PartialState)
    (f : Std.ExtTreeMap Nat Nat) (i : Nat) (tB tQ : List DeferredTransfer) (n : Nat)
    (h : Spec.Acc.roundSplit g t r e f = (i, tB, tQ, n)) (hinv : ((tgas t + f.values.sum : Nat) : Int) ≤ g) :
    ((dgas (r.take i) + tgas t + f.values.sum : Nat) : Int) ≤ g ∧ tgas tB + tgas tQ = tgas t ∧
      tB.length + tQ.length = t.length := by
  simp only [Spec.Acc.roundSplit, Prod.mk.injEq] at h
  obtain ⟨hi, hB, hQ, -⟩ := h
  rw [hi] at hB hQ
  have hp := partitionXfers_gas (((r.take i).flatMap fun w => w.digests.map (·.service)) ++ f.keys)
    e.accounts t []
  rw [hB, hQ] at hp
  refine ⟨?_, hp⟩
  have := getLastD_filter (List.range (r.length + 1))
    (fun k => decide ((((r.take k).flatMap fun w => w.digests.map fun x => (x.gasLimit : Int))).sum +
      (((t.map (·.gas)).sum + f.values.sum : Nat) : Int) ≤ g))
    (by simp only [List.take_zero, List.flatMap_nil, List.sum_nil, Int.zero_add, decide_eq_true_eq]
        exact hinv)
    (List.mem_range.mpr (Nat.succ_pos _))
  rw [hi] at this
  simp only [decide_eq_true_eq] at this
  have hc : (((r.take i).flatMap fun w => w.digests.map fun x => (x.gasLimit : Int))).sum =
      ((dgas (r.take i) : Nat) : Int) := by
    simp only [dgas]
    generalize r.take i = rr
    induction rr with
    | nil => simp
    | cons a l ih =>
      simp only [List.flatMap_cons, List.sum_append, ih]
      push_cast
      congr 1
      induction a.digests with
      | nil => simp
      | cons d ds ih2 => simp [ih2]
  rw [hc] at this
  simp only [tgas]
  push_cast at this ⊢
  omega

section
variable (params : Params) (entropy : List UInt8) (slot : Nat)

/-- **`RoundGasOK`**: one round $\Delta_*$ uses at most the gas it hands out (the free gas, the
    transfers' gas and the reports' digest limits), and pays $575 + l$ for each transfer it creates. -/
def RoundGasOK : Prop :=
  ∀ e t r f res, accPar params entropy slot e t r f = .ok res →
    (res.2.2.2.map (·.2)).sum ≤ f.values.sum + tgas t + dgas r ∧
      xferCost res.2.1 ≤ (res.2.2.2.map (·.2)).sum

theorem values_sum_empty : (∅ : Std.ExtTreeMap Nat Nat).values.sum = 0 := by
  rfl

/-- **Gas accounting of $\Delta_+$.** From a budget $g$ covering the pending transfers and the free
    gas, $\Delta_+$ creates some number $c$ of transfers with $575c \le g$, processes at most
    $|\mathbf{t}| + c$ transfers, and uses at most $g + g \cdot c$ gas in all. -/
theorem accSeq_gas (hR : RoundGasOK params entropy slot) :
    ∀ (fuel : Nat) (g : Int) (t : List DeferredTransfer) (r : List WorkReport) (e : PartialState)
      (f : Std.ExtTreeMap Nat Nat) res,
      accSeq params entropy slot fuel g t r e f = .ok res →
      ((tgas t + f.values.sum : Nat) : Int) ≤ g →
      ∃ c : Nat, (575 * c : Int) ≤ g ∧ res.2.2.2.2.length ≤ t.length + c ∧
        (((res.2.2.2.1.map (·.2)).sum : Nat) : Int) ≤ g + g * c := by
  intro fuel
  induction fuel with
  | zero => intro g t r e f res h; rw [accSeq] at h; cases h
  | succ fuel ih =>
    intro g t r e f res h hinv
    rw [Spec.Acc.accSeq_succ_eq] at h
    generalize hrs : Spec.Acc.roundSplit g t r e f = q at h
    obtain ⟨i, tB, tQ, n⟩ := q
    obtain ⟨hfit, hpg, hpl⟩ := roundSplit_gas g t r e f i tB tQ n hrs hinv
    simp only [] at h
    split at h
    · cases h
      refine ⟨0, by omega, by simp, by simp; omega⟩
    · cases hpar : accPar params entropy slot e tB (r.take i) f with
      | error err => rw [hpar] at h; cases h
      | ok x =>
        rw [hpar] at h
        obtain ⟨eS, tS, bS, uS⟩ := x
        obtain ⟨hU, hX⟩ := hR e tB (r.take i) f _ hpar
        simp only [] at hU hX
        rw [xferCost_eq] at hX
        simp only [bind, Except.bind] at h
        generalize hrec : accSeq params entropy slot fuel (g + ((tS.map (·.gas)).sum : Nat) -
          ((uS.map (·.2)).sum : Nat)) (tQ ++ tS) (r.drop i) eS ∅ = rr at h
        cases rr with
        | error err => cases h
        | ok y =>
          obtain ⟨j, e', b, u, td⟩ := y
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          have hinv' : ((tgas (tQ ++ tS) + (∅ : Std.ExtTreeMap Nat Nat).values.sum : Nat) : Int) ≤
              g + ((tS.map (·.gas)).sum : Nat) - ((uS.map (·.2)).sum : Nat) := by
            rw [values_sum_empty]
            simp only [tgas, List.map_append, List.sum_append] at hfit hU hpg ⊢
            push_cast at hfit hU hpg ⊢
            omega
          obtain ⟨c', hc1, hc2, hc3⟩ := ih _ _ _ _ _ _ hrec hinv'
          simp only [tgas] at hX hpg hU hfit
          generalize hgS : g + ((tS.map (·.gas)).sum : Nat) - ((uS.map (·.2)).sum : Nat) = gS at hc1 hc3
          have hg0 : (0 : Int) ≤ g := by omega
          have hgSle : gS ≤ g := by rw [← hgS]; push_cast; omega
          have hgS0 : (0 : Int) ≤ gS := by rw [← hgS]; push_cast at hfit ⊢; omega
          have hm1 : gS * (c' : Int) ≤ g * c' := Int.mul_le_mul_of_nonneg_right hgSle (Int.natCast_nonneg _)
          have hm2 : (((tS.map (·.gas)).sum : Nat) : Int) ≤ g * (tS.length : Int) := by
            cases tS with
            | nil => simp
            | cons a l =>
              have h1 : (1 : Int) ≤ ((a :: l).length : Int) := by simp; omega
              have h2 : g * 1 ≤ g * ((a :: l).length : Int) := Int.mul_le_mul_of_nonneg_left h1 hg0
              rw [Int.mul_one] at h2
              push_cast at hfit hU hX hpg ⊢
              omega
          refine ⟨tS.length + c', ?_, ?_, ?_⟩
          · push_cast; rw [← hgS] at hc1; push_cast at hc1; omega
          · simp only [List.length_append] at hc2 ⊢; omega
          · simp only [List.map_append, List.sum_append]
            push_cast at hc3 hm2 ⊢
            rw [Int.mul_add]
            have hgSe : gS = g + (((tS.map (·.gas)).sum : Nat) : Int) - (((uS.map (·.2)).sum : Nat) : Int) := by
              rw [← hgS]
            omega

end

end Spec.AccGas
