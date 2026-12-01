import JAM.Assurances

/-! # Characterisation of jam-lean's assurances transition (`JAM.assurances`)

The only facts about `JAM/Assurances.lean` that `lean/Refines/JamAssurances.lean` uses: the
assurances are checked in order (`checkAll`, each by `checkAssurance_eq`), then the outputs are
`availableReports` and `postRho`. -/

namespace Spec.Assurances

open JAM

/-- A loop that throws `e` at the first element satisfying `p`. -/
theorem forIn_throw_any {ε : Type} (l : List Nat) (p : Nat → Bool) (e : ε) :
    (do
      forIn (m := Except ε) l PUnit.unit (fun c _ =>
        if p c = true then do
          throw e
          pure (ForInStep.yield PUnit.unit)
        else pure (ForInStep.yield PUnit.unit))
      pure ()) =
      (if l.any p then .error e else .ok ()) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.forIn_cons]
    by_cases h : p x
    · simp [h]; rfl
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.any_cons, Bool.false_or] at ih ⊢
      exact ih

/-- `checkAssurance`, restated as a chain of conditions in jam-lean's order. -/
theorem checkAssurance_eq (crypto : Crypto) (i : AssurancesInput) (ρ : AvailAssignments)
    (prev : Option Nat) (a : Assurance) : checkAssurance crypto i ρ prev a =
    if ¬ a.assurer < i.activeEd.length then .error .badValidatorIndex
    else if (match prev with | some p => decide (¬ p < a.assurer) | none => false) then
      .error .notSortedOrUniqueAssurers
    else if ¬ crypto.edVerify (i.activeEd.getD a.assurer []) (assuranceMessage i.parent a.bitfield)
        a.signature.toList then .error .badSignature
    else if (List.range ρ.length).any (fun c => a.bitfield.getD c false && (ρ.getD c none).isNone) then
      .error .coreNotEngaged
    else .ok () := by
  unfold checkAssurance
  by_cases h1 : a.assurer < i.activeEd.length
  · simp only [h1, not_true_eq_false, ↓reduceIte]
    have tail : (if crypto.edVerify (i.activeEd.getD a.assurer []) (assuranceMessage i.parent a.bitfield)
            a.signature.toList = true then do
          forIn (m := Except AssurancesError) (List.range ρ.length) PUnit.unit fun c _ =>
            if (a.bitfield.getD c false && (ρ.getD c none).isNone) = true then do
              throw AssurancesError.coreNotEngaged
              pure (ForInStep.yield PUnit.unit)
            else pure (ForInStep.yield PUnit.unit)
          pure ()
        else do
          throw AssurancesError.badSignature
          forIn (m := Except AssurancesError) (List.range ρ.length) PUnit.unit fun c _ =>
            if (a.bitfield.getD c false && (ρ.getD c none).isNone) = true then do
              throw AssurancesError.coreNotEngaged
              pure (ForInStep.yield PUnit.unit)
            else pure (ForInStep.yield PUnit.unit)
          pure ()) =
        if ¬ crypto.edVerify (i.activeEd.getD a.assurer []) (assuranceMessage i.parent a.bitfield)
            a.signature.toList then .error .badSignature
        else if (List.range ρ.length).any (fun c => a.bitfield.getD c false && (ρ.getD c none).isNone) then
          .error .coreNotEngaged
        else .ok () := by
      by_cases hv : crypto.edVerify (i.activeEd.getD a.assurer []) (assuranceMessage i.parent a.bitfield)
          a.signature.toList = true
      · simp only [hv, ↓reduceIte, not_true_eq_false]
        exact forIn_throw_any _ _ _
      · simp only [hv, Bool.false_eq_true, ↓reduceIte, not_false_eq_true]; rfl
    cases prev with
    | none =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact tail
    | some p =>
      by_cases h2 : p < a.assurer
      · simp only [h2, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact tail
      · simp [h2]; rfl
  · simp [h1]; rfl

/-- Every assurance checked in turn, from the previous assurer `prev`. -/
def checkAll (crypto : Crypto) (i : AssurancesInput) (ρ : AvailAssignments) :
    Option Nat → List Assurance → Except AssurancesError Unit
  | _, [] => .ok ()
  | prev, a :: t =>
    match checkAssurance crypto i ρ prev a with
    | .error e => .error e
    | .ok () => checkAll crypto i ρ (some a.assurer) t

/-- $\mathbf{R}$: the reports of the cores (in core order) that more than two thirds of $|\kappa|$ assure. -/
def availableReports (i : AssurancesInput) (ρ : AvailAssignments) (xs : List Assurance) :
    List WorkReport :=
  (List.range ρ.length).filterMap fun c =>
    if 3 * (xs.filter fun a => a.bitfield.getD c false).length > 2 * i.activeEd.length then
      (ρ.getD c none).map (·.guarantee.report) else none

/-- $\rho$ after assurances, given $\mathbf{R}$. -/
def postRho (params : Params) (i : AssurancesInput) (ρ : AvailAssignments) (R : List WorkReport) :
    AvailAssignments :=
  (List.range ρ.length).map fun c =>
    match ρ.getD c none with
    | none => none
    | some p =>
      if R.any (·.encode == p.guarantee.report.encode) || i.slot ≥ p.time + params.assuranceTimeout ||
          i.activeEd.length ≠ i.postActiveCount then none
      else some p

theorem forIn_checks (crypto : Crypto) (i : AssurancesInput) (ρ : AvailAssignments)
    (xs : List Assurance) (prev : Option Nat) {β : Type} (k : Option Nat → Except AssurancesError β)
    (hk : ∀ p, k p = k none) :
    (do
      let r ← forIn (m := Except AssurancesError) xs prev (fun a r => do
        checkAssurance crypto i ρ r a
        pure (ForInStep.yield (some a.assurer)))
      k r) =
    match checkAll crypto i ρ prev xs with
    | .error e => .error e
    | .ok () => k none := by
  induction xs generalizing prev with
  | nil => simp [checkAll, hk]
  | cons a t ih =>
    rw [List.forIn_cons]
    simp only [checkAll]
    cases h : checkAssurance crypto i ρ prev a with
    | error e => rfl
    | ok u => exact ih _

/-- `assurances`: the checks, then $(\mathbf{R}, \rho')$. -/
theorem assurances_eq (params : Params) (crypto : Crypto) (i : AssurancesInput) (ρ : AvailAssignments)
    (xs : List Assurance) : assurances params crypto i ρ xs =
    match checkAll crypto i ρ none xs with
    | .error e => .error e
    | .ok () => .ok (availableReports i ρ xs, postRho params i ρ (availableReports i ρ xs)) := by
  unfold assurances
  exact forIn_checks crypto i ρ xs none _ (fun _ => rfl)

/-- $|\mathbf{R}| \leq |\rho|$: an accepted assurances extrinsic makes at most one report available per slot
    of $\rho$ (STF audit M2: bounds the availability load of $\pi'_C$). -/
theorem assurances_ok_length (params : Params) (crypto : Crypto) (i : AssurancesInput) (ρ : AvailAssignments)
    (xs : List Assurance) (R : List WorkReport) (ρ' : AvailAssignments)
    (h : assurances params crypto i ρ xs = .ok (R, ρ')) : R.length ≤ ρ.length := by
  rw [assurances_eq] at h
  split at h
  · cases h
  · cases h
    unfold availableReports
    have := List.length_filterMap_le (fun c =>
      if 3 * (xs.filter fun a => a.bitfield.getD c false).length > 2 * i.activeEd.length then
        (ρ.getD c none).map (·.guarantee.report) else none) (List.range ρ.length)
    simpa using this

/-- $\mathsf{X}_A$: the 13 octets of "jam_available". -/
theorem Xavailable_eq : Xavailable = [106, 97, 109, 95, 97, 118, 97, 105, 108, 97, 98, 108, 101] := by
  decide +kernel

/-- The message an assurance signs. -/
theorem assuranceMessage_eq (parent : Hash) (bits : List Bool) : assuranceMessage parent bits =
    Xavailable ++ (Blake2b.hash256 ⟨(Codec.blob parent ++ Codec.bits bits).toArray⟩).toList := rfl

end Spec.Assurances
