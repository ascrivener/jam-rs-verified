import Spec.AccumulateTop
import Spec.JamAccumulate.AccPar
import Spec.JamAccumulate.PsiAGas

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

/-! ## One round: $\Delta_*$ from the per-service facts about $\Psi_A$ -/

theorem sum_map_add {α : Type} (l : List α) (a b : α → Nat) :
    (l.map fun x => a x + b x).sum = (l.map a).sum + (l.map b).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_le {α : Type} (l : List α) (a b : α → Nat) (h : ∀ x ∈ l, a x ≤ b x) :
    (l.map a).sum ≤ (l.map b).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem sum_map_zero {α : Type} (l : List α) : (l.map fun _ => (0 : Nat)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]

theorem le_sum_of_mem' {x : Nat} {l : List Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

theorem sum_ite_nodup (ss : List Nat) (hnd : ss.Nodup) (k w : Nat) :
    (ss.map fun s => if k = s then w else 0).sum ≤ w := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases hk : k = s
    · subst hk
      have : (ss.map fun s => if k = s then w else 0).sum = 0 := by
        rw [List.map_congr_left (g := fun _ => 0) (fun y hy => by
          have : k ≠ y := fun h => hnd.1 (h ▸ hy)
          simp [this]), sum_map_zero]
      simp [this]
    · simp only [hk, ite_false, Nat.zero_add]; exact ih hnd.2

/-- **Splitting a list by distinct keys never double-counts.** -/
theorem sum_filter_nodup {α : Type} (ss : List Nat) (hnd : ss.Nodup) (L : List α) (key w : α → Nat) :
    (ss.map fun s => ((L.filter fun x => key x == s).map w).sum).sum ≤ (L.map w).sum := by
  induction L with
  | nil => simp [sum_map_zero]
  | cons x L ih =>
    have heq : (ss.map fun s => (((x :: L).filter fun x => key x == s).map w).sum) =
        ss.map fun s => (if key x = s then w x else 0) + ((L.filter fun x => key x == s).map w).sum := by
      apply List.map_congr_left
      intro s _
      by_cases h : key x = s <;> simp [h]
    rw [heq, sum_map_add]
    have := sum_ite_nodup ss hnd (key x) (w x)
    simp only [List.map_cons, List.sum_cons]
    omega

theorem extTreeMap_values_toList (t : Std.ExtTreeMap Nat Nat) : t.values = t.toList.map Prod.snd := by
  rcases t with ⟨inner⟩
  show inner.values = (Std.ExtDTreeMap.Const.toList inner).map Prod.snd
  induction inner using Std.ExtDTreeMap.inductionOn with
  | mk m =>
    show m.values = (Std.DTreeMap.Const.toList m).map Prod.snd
    have h := Std.DTreeMap.Const.foldr_eq_foldr_toList (t := m)
      (f := fun (_ : Nat) (v : Nat) (l : List Nat) => v :: l) (init := [])
    show m.foldr (fun _ v l => v :: l) [] = _
    rw [h]
    induction (Std.DTreeMap.Const.toList m) with
    | nil => rfl
    | cons x xs ih => simp [ih]

theorem getD_le_filter (f : Std.ExtTreeMap Nat Nat) (s : Nat) :
    f.getD s 0 ≤ ((f.toList.filter fun x => x.1 == s).map (·.2)).sum := by
  rw [Std.ExtTreeMap.getD_eq_getD_getElem?]
  cases h : f[s]? with
  | none => simp
  | some v =>
    have hm : (s, v) ∈ f.toList.filter fun x => x.1 == s :=
      List.mem_filter.mpr ⟨Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr h, by simp⟩
    simp only [Option.getD_some]
    exact le_sum_of_mem' (List.mem_map.mpr ⟨(s, v), hm, rfl⟩)

theorem sum_getD_nodup (ss : List Nat) (hnd : ss.Nodup) (f : Std.ExtTreeMap Nat Nat) :
    (ss.map fun s => f.getD s 0).sum ≤ f.values.sum := by
  rw [extTreeMap_values_toList]
  exact Nat.le_trans (sum_map_le _ _ _ fun s _ => getD_le_filter f s)
    (sum_filter_nodup ss hnd f.toList (·.1) (·.2))

theorem flatMap_filter_map (r : List WorkReport) (s : Nat) :
    (r.flatMap fun w => (w.digests.filter (·.service == s)).map (·.gasLimit)) =
      ((r.flatMap (·.digests)).filter fun d => d.service == s).map (·.gasLimit) := by
  induction r with
  | nil => simp
  | cons a r ih => simp [List.flatMap_cons, List.filter_append, ih]

theorem dgas_eq (r : List WorkReport) : dgas r = ((r.flatMap (·.digests)).map (·.gasLimit)).sum := by
  simp only [dgas]
  induction r with
  | nil => simp
  | cons a r ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem xferCost_flatMap {α : Type} (l : List α) (F : α → List DeferredTransfer) :
    xferCost (l.flatMap F) = (l.map fun x => xferCost (F x)).sum := by
  induction l with
  | nil => simp [xferCost]
  | cons x l ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
    rw [show xferCost (F x ++ l.flatMap F) = xferCost (F x) + xferCost (l.flatMap F) by
      simp [xferCost, List.map_append, List.sum_append], ih]

section
variable (params : Params) (entropy : List UInt8) (slot : Nat)

/-- **`PsiAGasOK`** (the handler facts): every $\Psi_A$ run uses at most the gas it is given, and its
    deferred transfers cost at most the gas it used ($\Omega_T + l$ each). -/
def PsiAGasOK : Prop :=
  ∀ e s g inputs, (psiA params entropy e slot s g inputs).gasUsed ≤ g ∧
    xferCost (psiA params entropy e slot s g inputs).xfers ≤ (psiA params entropy e slot s g inputs).gasUsed

/-- **`PsiAGasOK` holds** for every parameter set, entropy and slot: Ψ_A uses at most its gas
    (`Spec.Acc.psiA_gasUsed_le`) and its deferred transfers cost at most the gas it used
    (`Spec.Acc.psiA_xferW_le`; `xferW` is `xferCost`). -/
theorem psiAGasOK_holds : PsiAGasOK params entropy slot := fun e s g inputs =>
  ⟨Spec.Acc.psiA_gasUsed_le params entropy e slot s g inputs, Spec.Acc.psiA_xferW_le params entropy e slot s g inputs⟩

/-- The gas $\Delta_1$ hands service `s`. -/
def gOf (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat) (s : Nat) : Nat :=
  f.getD s 0 + ((t.filter (·.dest == s)).map (·.gas)).sum +
    (r.flatMap fun w => (w.digests.filter (·.service == s)).map (·.gasLimit)).sum

theorem accOf_gas (hP : PsiAGasOK params entropy slot) (e : PartialState) (t : List DeferredTransfer)
    (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat) (s : Nat) :
    (Spec.Acc.accOf params entropy slot e t r f s).gasUsed ≤ gOf t r f s ∧
      xferCost (Spec.Acc.accOf params entropy slot e t r f s).xfers ≤
        (Spec.Acc.accOf params entropy slot e t r f s).gasUsed := by
  have ho : (Spec.Acc.oOf params entropy slot e t r f s).gasUsed ≤ gOf t r f s ∧
      xferCost (Spec.Acc.oOf params entropy slot e t r f s).xfers ≤
        (Spec.Acc.oOf params entropy slot e t r f s).gasUsed := by
    rw [Spec.Acc.oOf_eq]
    split
    · exact hP _ _ _ _
    · simp [Spec.Acc.noOut, xferCost]
  simp only [Spec.Acc.accOf, discardIfBoth]
  split
  · exact ⟨ho.1, by simp [xferCost]⟩
  · exact ho


end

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

/-- **`RoundGasOK` from the handler facts.** -/
theorem roundGasOK_of (hP : PsiAGasOK params entropy slot) : RoundGasOK params entropy slot := by
  intro e t r f res h
  rw [Spec.Acc.accPar_eq] at h
  simp only [] at h
  split at h
  · cases h
  · cases h
    have hnd : (Spec.Acc.ssOf t r f).Nodup :=
      (List.mergeSort_perm _ _).nodup_iff.mpr (Spec.Acc.nodup_eraseDups _)
    simp only [List.map_map, Function.comp_def]
    refine ⟨?_, ?_⟩
    · refine Nat.le_trans (sum_map_le _ _ (gOf t r f) fun s _ => (accOf_gas params entropy slot hP e t r f s).1) ?_
      show (List.map (fun s => (f.getD s 0 + ((t.filter (·.dest == s)).map (·.gas)).sum) +
        (r.flatMap fun w => (w.digests.filter (·.service == s)).map (·.gasLimit)).sum) _).sum ≤ _
      rw [sum_map_add, sum_map_add]
      have h1 := sum_getD_nodup _ hnd f
      have h2 := sum_filter_nodup _ hnd t (·.dest) (·.gas)
      have h3 := sum_filter_nodup _ hnd (r.flatMap (·.digests)) (·.service) (·.gasLimit)
      simp only [flatMap_filter_map]
      rw [dgas_eq]
      simp only [tgas]
      omega
    · rw [xferCost_flatMap]
      exact sum_map_le _ _ _ fun s _ => (accOf_gas params entropy slot hP e t r f s).2

end

/-- Each statistics entry's $T$ is at most the number of processed transfers, and its $G$ at most
    the total gas use. -/
theorem statsOf_TG_le (acc : List WorkReport) (t : List DeferredTransfer) (u : List (Nat × Nat)) :
    ∀ x ∈ Spec.AccTop.statsOf acc t u, x.2.2.1 ≤ t.length ∧ x.2.2.2 ≤ (u.map (·.2)).sum := by
  intro x hx
  simp only [Spec.AccTop.statsOf, List.mem_filterMap] at hx
  obtain ⟨s, -, hs⟩ := hx
  split at hs
  · simp at hs
  · rename_i hne
    cases hs
    clear hne
    refine ⟨List.length_filter_le _ _, ?_⟩
    dsimp only
    induction u with
    | nil => simp
    | cons a u ih =>
      by_cases h : a.1 = s <;> simp [h] <;> omega

/-- **The $T$ and $G$ bound of jam-lean's accumulation statistics**, from the handler facts: with
    $g$ the block's accumulation gas, every entry has $575 \cdot T \le g$ and
    $G \le g + g \cdot \lfloor g/575 \rfloor$. -/
theorem stats_TG_le (params : Params) (pre : AccState) (slot : Nat) (reports : List WorkReport)
    (hP : PsiAGasOK params pre.entropy slot) (res)
    (hres : accSeq params pre.entropy slot (Spec.Acc.accPrep params pre slot reports).2.2
      (Spec.Acc.accPrep params pre slot reports).2.1 [] (Spec.Acc.accPrep params pre slot reports).1
      pre.pstate pre.pstate.alwaysAcc = .ok res) :
    ∀ x ∈ Spec.AccTop.statsOf ((Spec.Acc.accPrep params pre slot reports).1.take res.1) res.2.2.2.2 res.2.2.2.1,
      575 * x.2.2.1 ≤ (Spec.Acc.accPrep params pre slot reports).2.1 ∧
        x.2.2.2 ≤ (Spec.Acc.accPrep params pre slot reports).2.1 +
          (Spec.Acc.accPrep params pre slot reports).2.1 * ((Spec.Acc.accPrep params pre slot reports).2.1 / 575) := by
  intro x hx
  have hg : (Spec.Acc.accPrep params pre slot reports).2.1 =
      max params.blockAccGas (params.reportAccGas * params.coreCount + pre.pstate.alwaysAcc.values.sum) := rfl
  generalize hG : (Spec.Acc.accPrep params pre slot reports).2.1 = g at hres hg ⊢
  have hinv : ((tgas [] + pre.pstate.alwaysAcc.values.sum : Nat) : Int) ≤ (g : Int) := by
    simp only [tgas, List.map_nil, List.sum_nil, Nat.zero_add]
    have : pre.pstate.alwaysAcc.values.sum ≤ g := by rw [hg]; omega
    exact_mod_cast this
  obtain ⟨c, hc1, hc2, hc3⟩ := accSeq_gas params pre.entropy slot (roundGasOK_of params pre.entropy slot hP)
    _ _ _ _ _ _ res hres hinv
  obtain ⟨hT, hGu⟩ := statsOf_TG_le _ _ _ x hx
  have hc1' : 575 * c ≤ g := by omega
  have hc3' : (res.2.2.2.1.map (·.2)).sum ≤ g + g * c := Int.ofNat_le.mp (by push_cast; exact hc3)
  have hcd : c ≤ g / 575 := (Nat.le_div_iff_mul_le (by decide)).mpr (by rw [Nat.mul_comm]; exact hc1')
  have hgc : g * c ≤ g * (g / 575) := Nat.mul_le_mul_left _ hcd
  simp only [List.length_nil, Nat.zero_add] at hc2
  constructor <;> omega

end Spec.AccGas
