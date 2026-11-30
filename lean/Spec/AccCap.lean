import Spec.AccGas

/-! # Counting the outputs of $\Delta_+$

Bounds on the lengths of $\Delta_+$'s outputs by quantities the block fixes: the reports' digest count,
the free-gas services and the processed transfers. The block-import capacity argument
(`Refines.JamAccumulate.SeqCap`) uses them to show that every vector the Rust run builds fits. -/

namespace Spec.AccCap

open JAM Spec.Acc Spec.AccGas

/-- The number of digests the reports carry. -/
def digcount (r : List WorkReport) : Nat := (r.flatMap (·.digests)).length

theorem digcount_eq (r : List WorkReport) : digcount r = (r.flatMap fun w => w.digests.map (·.service)).length := by
  simp only [digcount, List.length_flatMap, List.length_map]

theorem digcount_eq_sum (r : List WorkReport) : digcount r = (r.map (·.digests.length)).sum := by
  simp only [digcount, List.length_flatMap]

theorem digcount_take_drop (r : List WorkReport) (i : Nat) :
    digcount (r.take i) + digcount (r.drop i) = digcount r := by
  simp only [digcount, ← List.length_append, ← List.flatMap_append, List.take_append_drop]

theorem digcount_drop_le (r : List WorkReport) (i : Nat) : digcount (r.drop i) ≤ digcount r := by
  have := digcount_take_drop r i; omega

theorem length_eraseDups_le : ∀ (n : Nat) (l : List Nat), l.length ≤ n → l.eraseDups.length ≤ l.length
  | _, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | n + 1, a :: xs, h => by
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    have h1 := List.length_filter_le (fun b => !b == a) xs
    have h2 := length_eraseDups_le n (xs.filter fun b => !b == a) (by simp at h; omega)
    omega

/-- $|\mathbf{s}| \le$ digests $+ |\mathbf{f}| + |\mathbf{t}|$. -/
theorem ssOf_length_le (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat) :
    (ssOf t r f).length ≤ digcount r + f.size + t.length := by
  simp only [ssOf, List.length_mergeSort]
  refine Nat.le_trans (length_eraseDups_le _ _ (Nat.le_refl _)) ?_
  simp only [List.length_append, List.length_map, Std.ExtTreeMap.length_keys, digcount_eq, Nat.le_refl]

section
variable (params : Params) (entropy : List UInt8) (slot : Nat)

/-- One round's yields and gas uses number at most its services. -/
theorem accPar_out_len (e : PartialState) (t : List DeferredTransfer) (r : List WorkReport)
    (f : Std.ExtTreeMap Nat Nat) {res} (h : accPar params entropy slot e t r f = .ok res) :
    res.2.2.1.length ≤ (ssOf t r f).length ∧ res.2.2.2.length = (ssOf t r f).length := by
  rw [accPar_eq] at h
  simp only [] at h
  split at h
  · cases h
  · cases h
    exact ⟨List.length_filterMap_le _ _, List.length_map _⟩

/-- One round's new transfers: $575 \cdot |\mathbf{t}^*|$ is at most the round's gas use. -/
theorem accPar_xfers_le (hR : RoundGasOK params entropy slot) (e : PartialState) (t : List DeferredTransfer)
    (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat) {res} (h : accPar params entropy slot e t r f = .ok res) :
    575 * res.2.1.length + tgas res.2.1 ≤ (res.2.2.2.map (·.2)).sum ∧
      (res.2.2.2.map (·.2)).sum ≤ f.values.sum + tgas t + dgas r := by
  obtain ⟨hU, hX⟩ := hR e t r f res h
  rw [xferCost_eq] at hX
  exact ⟨hX, hU⟩

/-- The gas $\Delta_1$ hands the round's services sums to at most the free gas, the transfers' gas and the
    reports' digest limits. -/
theorem ss_gOf_le (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat) :
    ((ssOf t r f).map (gOf t r f)).sum ≤ f.values.sum + tgas t + dgas r := by
  have hnd : (ssOf t r f).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.mpr (Spec.Acc.nodup_eraseDups _)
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

/-- **One round's new transfers**, whether or not $\Delta_*$ succeeds: each costs at least 575, paid
    from the gas the round hands out. -/
theorem ss_xfers_le (hP : PsiAGasOK params entropy slot) (e : PartialState) (t : List DeferredTransfer)
    (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat) :
    575 * ((ssOf t r f).flatMap fun s => (accOf params entropy slot e t r f s).xfers).length ≤
      f.values.sum + tgas t + dgas r := by
  have hc : xferCost ((ssOf t r f).flatMap fun s => (accOf params entropy slot e t r f s).xfers) ≤
      f.values.sum + tgas t + dgas r := by
    rw [xferCost_flatMap]
    refine Nat.le_trans (sum_map_le _ _ (gOf t r f) fun s _ =>
      Nat.le_trans (accOf_gas params entropy slot hP e t r f s).2 (accOf_gas params entropy slot hP e t r f s).1) ?_
    exact ss_gOf_le t r f
  rw [xferCost_eq] at hc
  omega

/-- Each service's outcome provides at most as many preimages as the gas it used
    (`Spec.Acc.psiA_provisions_le`: each `provide` charges at least one unit). -/
theorem accOf_prov (e : PartialState) (t : List DeferredTransfer) (r : List WorkReport)
    (f : Std.ExtTreeMap Nat Nat) (s : Nat) :
    (accOf params entropy slot e t r f s).provisions.size ≤ (accOf params entropy slot e t r f s).gasUsed := by
  have hp : ∀ e s g inputs, (psiA params entropy e slot s g inputs).provisions.size ≤
      (psiA params entropy e slot s g inputs).gasUsed :=
    fun e s g inputs => Spec.Acc.psiA_provisions_le params entropy e slot s g inputs
  have ho : (oOf params entropy slot e t r f s).provisions.size ≤ (oOf params entropy slot e t r f s).gasUsed := by
    rw [oOf_eq]
    split
    · exact hp _ _ _ _
    · simp [noOut]
  simp only [accOf, discardIfBoth]
  split
  · simpa using ho
  · exact ho

/-- **The round's provisions**: their number is at most the gas the round hands out. -/
theorem ss_prov_le (e : PartialState) (t : List DeferredTransfer) (r : List WorkReport)
    (f : Std.ExtTreeMap Nat Nat) :
    ((ssOf t r f).map fun s => (accOf params entropy slot e t r f s).provisions.size).sum ≤
      f.values.sum + tgas t + dgas r :=
  Nat.le_trans (sum_map_le _ _ (gOf t r f) fun s _ => Nat.le_trans (accOf_prov params entropy slot e t r f s)
    (accOf_gas params entropy slot (psiAGasOK_holds params entropy slot) e t r f s).1) (ss_gOf_le t r f)

/-- **The outputs of $\Delta_+$**: its yields and its gas uses each number at most the reports'
    digests, plus the free-gas services, plus the transfers it processes. -/
theorem accSeq_out_len :
    ∀ (fuel : Nat) (g : Int) (t : List DeferredTransfer) (r : List WorkReport) (e : PartialState)
      (f : Std.ExtTreeMap Nat Nat) res,
      accSeq params entropy slot fuel g t r e f = .ok res →
      res.2.2.1.length ≤ digcount r + f.size + res.2.2.2.2.length ∧
        res.2.2.2.1.length ≤ digcount r + f.size + res.2.2.2.2.length := by
  intro fuel
  induction fuel with
  | zero => intro g t r e f res h; rw [accSeq] at h; cases h
  | succ fuel ih =>
    intro g t r e f res h
    rw [accSeq_succ_eq] at h
    generalize hrs : roundSplit g t r e f = q at h
    obtain ⟨i, tB, tQ, n⟩ := q
    simp only [] at h
    split at h
    · cases h; simp
    · cases hpar : accPar params entropy slot e tB (r.take i) f with
      | error err => rw [hpar] at h; cases h
      | ok x =>
        rw [hpar] at h
        obtain ⟨eS, tS, bS, uS⟩ := x
        obtain ⟨hb, hu⟩ := accPar_out_len params entropy slot e tB (r.take i) f hpar
        have hss := ssOf_length_le tB (r.take i) f
        simp only [bind, Except.bind] at h
        generalize hrec : accSeq params entropy slot fuel (g + ((tS.map (·.gas)).sum : Nat) -
          ((uS.map (·.2)).sum : Nat)) (tQ ++ tS) (r.drop i) eS ∅ = rr at h
        cases rr with
        | error err => cases h
        | ok y =>
          obtain ⟨j, e', b, u, td⟩ := y
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          obtain ⟨ih1, ih2⟩ := ih _ _ _ _ _ _ hrec
          have hdc := digcount_take_drop r i
          have h0 : (∅ : Std.ExtTreeMap Nat Nat).size = 0 := Std.ExtTreeMap.size_empty
          simp only [h0] at ih1 ih2
          simp only [List.length_append] at hb hu ih1 ih2 ⊢
          constructor <;> omega

end

end Spec.AccCap
