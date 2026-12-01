import Refines.JamStatisticsFits

/-! # The service statistics of an accepted block fit in `u64`

`serviceStats_fits`: every record of jam-lean's $\pi'_S$ satisfies `SFits` when the incoming reports
are those of an accepted guarantees extrinsic (at most one per core, each core below $\mathsf{C}$, each
within the work-package limits and with at most $\mathsf{I}$ digests), $\mathsf{C}$ times the limits
is below $2^{64}$, the preimages' count plus total length is below $2^{64}$, and the accumulation
statistics are below $2^{64}$. -/

namespace Refines.JamStatistics

open JAM Spec.Statistics

/-- A list of naturals strictly ascending and below `C` has at most `C` elements. -/
theorem length_le_of_pairwise_lt (l : List Nat) (C : Nat) (hp : l.Pairwise (· < ·))
    (hb : ∀ x ∈ l, x < C) : l.length ≤ C := by
  have hn : l.Nodup := hp.imp (fun h => Nat.ne_of_lt h)
  have hs : l ⊆ List.range C := fun x hx => List.mem_range.mpr (hb x hx)
  simpa using (hn.subperm hs).length_le

/-- A filtered sum over all digests is at most the number of reports times a per-report bound. -/
theorem digests_filter_sum_le (I : List WorkReport) (p : WorkDigest → Bool) (f : WorkDigest → Nat)
    (B : Nat) (hb : ∀ r ∈ I, (r.digests.map f).sum ≤ B) :
    (((I.flatMap (·.digests)).filter p).map f).sum ≤ I.length * B := by
  induction I with
  | nil => simp
  | cons r I ih =>
    simp only [List.flatMap_cons, List.filter_append, List.map_append, List.sum_append,
      List.length_cons, Nat.succ_mul]
    have h1 : (((r.digests.filter p).map f).sum) ≤ (r.digests.map f).sum := by
      clear ih hb
      induction r.digests with
      | nil => simp
      | cons d ds ihd => by_cases hd : p d <;> simp [hd] <;> omega
    have h2 := hb r (by simp)
    have h3 := ih (fun r' hr' => hb r' (by simp [hr']))
    omega

theorem filter_sum_le {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) :
    ((l.filter p).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.filter_cons]; split
    · simp only [List.map_cons, List.sum_cons]; omega
    · simp only [List.map_cons, List.sum_cons]; omega

theorem lookup_mem {β : Type} (l : List (Nat × β)) (s : Nat) (x : β) (h : l.lookup s = some x) :
    (s, x) ∈ l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    obtain ⟨k, v⟩ := a
    simp only [List.lookup_cons] at h
    by_cases hk : s = k
    · subst hk; simp at h; subst h; simp
    · have : (s == k) = false := by simpa using hk
      rw [this] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- **The service statistics of an accepted block fit in `u64`.** -/
theorem serviceStats_fits (params : Params) (I : List WorkReport) (P : List (Nat × List UInt8))
    (acc : List (Nat × AccStat))
    (hI : orderedUniqByNat (·.core) I = true) (hcore : ∀ r ∈ I, r.core < params.coreCount)
    (hL : ∀ r ∈ I, Spec.Reports.LoadOK params r ∧ r.digests.length ≤ params.maxPackageItems)
    (hlim : params.coreCount * (params.packageRefGas + params.maxPackageImports +
      params.maxPackageExports + params.maxPackageXts + params.maxInputSize + params.maxPackageItems) < 2 ^ 64)
    (hP : P.length + (P.map (·.2.length)).sum < 2 ^ 64)
    (hA : ∀ x ∈ acc, x.2.1 < 2 ^ 64 ∧ x.2.2.1 < 2 ^ 64 ∧ x.2.2.2 < 2 ^ 64) :
    ∀ (s : Nat) r, (serviceStats I P acc)[s]? = some r → Bridge.SFits r := by
  intro s r hr
  rw [serviceStats_getElem?] at hr
  split at hr
  case isFalse => cases hr
  have hIC : I.length ≤ params.coreCount := by
    have := length_le_of_pairwise_lt (I.map (·.core)) params.coreCount
      (Spec.Reports.orderedUniqByNat_pairwise _ _ hI) (by simpa using hcore)
    simpa using this
  have hmul : ∀ B, B ≤ params.packageRefGas + params.maxPackageImports + params.maxPackageExports +
      params.maxPackageXts + params.maxInputSize + params.maxPackageItems → I.length * B < 2 ^ 64 :=
    fun B hB => lt_of_le_of_lt (Nat.mul_le_mul hIC hB) hlim
  have bnd : ∀ (f : WorkDigest → Nat) (B : Nat), (∀ r ∈ I, (r.digests.map f).sum ≤ B) →
      B ≤ params.packageRefGas + params.maxPackageImports + params.maxPackageExports +
        params.maxPackageXts + params.maxInputSize + params.maxPackageItems →
      (((I.flatMap (·.digests)).filter (·.service == s)).map f).sum < 2 ^ 64 :=
    fun f B hb hB => lt_of_le_of_lt (digests_filter_sum_le I _ f B hb) (hmul B hB)
  have bcount : ((I.flatMap (·.digests)).filter (·.service == s)).length < 2 ^ 64 := by
    have := bnd (fun _ => 1) params.maxPackageItems (fun r hr => by simpa using (hL r hr).2) (by omega)
    simpa using this
  have bps : (P.filter (·.1 == s)).length < 2 ^ 64 :=
    lt_of_le_of_lt (List.length_filter_le _ _) (by omega)
  have bpl : ((P.filter (·.1 == s)).map fun p => p.2.length).sum < 2 ^ 64 := by
    exact lt_of_le_of_lt (filter_sum_le P _ _) (show (P.map (·.2.length)).sum < 2 ^ 64 by omega)
  have bacc : ((acc.lookup s).getD (0, 0, 0)).1 < 2 ^ 64 ∧ ((acc.lookup s).getD (0, 0, 0)).2.1 < 2 ^ 64 ∧
      ((acc.lookup s).getD (0, 0, 0)).2.2 < 2 ^ 64 := by
    cases hl : acc.lookup s with
    | none => simp
    | some x => simpa using hA _ (lookup_mem acc s x hl)
  cases hr
  simp only [Bridge.SFits, servRec]
  refine ⟨bps, bpl, bcount, ?_, ?_, ?_, ?_, ?_, bacc.1, bacc.2.1, bacc.2.2⟩
  · exact bnd (·.gasUsed) params.packageRefGas (fun r hr => (hL r hr).1.1) (by omega)
  · exact bnd (·.importCount) params.maxPackageImports (fun r hr => (hL r hr).1.2.1) (by omega)
  · exact bnd (·.extrinsicCount) params.maxPackageXts (fun r hr => (hL r hr).1.2.2.2.1) (by omega)
  · exact bnd (·.extrinsicSize) params.maxInputSize
      (fun r hr => le_trans (sum_map_mono _ _ _ (fun d => Nat.le_add_right _ _)) (hL r hr).1.2.2.2.2.1)
      (by omega)
  · exact bnd (·.exportCount) params.maxPackageExports (fun r hr => (hL r hr).1.2.2.1) (by omega)

end Refines.JamStatistics
