import JAM.Reports

/-! # Characterisation of jam-lean's guarantees transition (`JAM.guarantees`)

The only facts about `JAM/Reports.lean` that `lean/Refines/JamReports*.lean` use. -/

namespace Spec.Reports

open JAM

/-- The digests of a report checked in turn: each service present in δ with $d_g \ge$ its minimum
    accumulation gas. -/
def checkServices (δ : Accounts) : List WorkDigest → Except ReportsError Unit
  | [] => .ok ()
  | d :: ds =>
    match δ.get? d.service with
    | none => .error .badServiceId
    | some a => if d.gasLimit ≥ a.minAccGas then checkServices δ ds else .error .serviceItemGasTooLow

theorem forIn_services (δ : Accounts) (ds : List WorkDigest) :
    (forIn (m := Except ReportsError) ds PUnit.unit (fun d _ => do
      let some a := δ.get? d.service | throw .badServiceId
      unless d.gasLimit ≥ a.minAccGas do throw .serviceItemGasTooLow
      pure (ForInStep.yield PUnit.unit))) = checkServices δ ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.forIn_cons]
    simp only [checkServices]
    cases h : δ.get? d.service with
    | none => rfl
    | some a =>
      by_cases hg : d.gasLimit ≥ a.minAccGas
      · simp only [hg, ↓reduceIte]; exact ih
      · simp only [hg, ↓reduceIte]; rfl

/-- A loop that throws `e` at the first element failing `P`. -/
theorem forIn_unless {α ε : Type} (l : List α) (P : α → Bool) (e : ε) :
    (forIn (m := Except ε) l PUnit.unit (fun a _ => do
      unless P a do throw e
      pure (ForInStep.yield PUnit.unit))) = (if l.all P then .ok PUnit.unit else .error e) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.forIn_cons]
    by_cases h : P x
    · simp only [h, List.all_cons, Bool.true_and]; exact ih
    · simp [h]; rfl

end Spec.Reports
