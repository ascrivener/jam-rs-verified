import Generated.JamAssurances.Funs
import Bridge.JamCodec
import JAM.Assurances

/-! # Assurances crate bridges (`crates/jam-assurances`)

Field-by-field and constructor-by-constructor translations to jam-lean's `JAM/Assurances.lean`
types, each injective (the assignment sequence and the result under the reports' order
invariant `Bridge.ReportSorted`, as for `Bridge.guarantee`). -/

open Aeneas Aeneas.Std Result

namespace Bridge

/-- A Rust `AssurancesInput` as jam-lean's. -/
def assurancesInput (i : jam_assurances.AssurancesInput) : JAM.AssurancesInput where
  slot := i.slot.val
  parent := ablob i.parent
  activeEd := i.active_ed.val.map hashList
  postActiveCount := i.post_active_count.val

/-- A Rust `AssurancesError` as jam-lean's. -/
def assurancesError : jam_assurances.AssurancesError → JAM.AssurancesError
  | .BadValidatorIndex => .badValidatorIndex
  | .CoreNotEngaged => .coreNotEngaged
  | .BadSignature => .badSignature
  | .NotSortedOrUniqueAssurers => .notSortedOrUniqueAssurers

/-- A Rust $\rho$ as jam-lean's `AvailAssignments`. -/
def availAssignments (ρ : List (Option jam_codec.AvailAssignment)) : JAM.AvailAssignments :=
  ρ.map (Option.map availAssignment)

/-- The Rust result of the transition as jam-lean's. -/
def assurancesResult :
    core.result.Result ((alloc.vec.Vec jam_codec.WorkReport) ×
      (alloc.vec.Vec (Option jam_codec.AvailAssignment))) jam_assurances.AssurancesError →
    Except JAM.AssurancesError (List JAM.WorkReport × JAM.AvailAssignments)
  | .Ok (r, o) => .ok (r.val.map workReport, availAssignments o.val)
  | .Err e => .error (assurancesError e)

/-- Every report in a Rust $\rho$ carries the order invariants. -/
def RhoSorted (ρ : List (Option jam_codec.AvailAssignment)) : Prop :=
  ∀ o ∈ ρ, ∀ a, o = some a → ReportSorted a.guarantee.report

theorem assurancesInput_injective : Function.Injective assurancesInput := by
  rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h
  simp only [assurancesInput, JAM.AssurancesInput.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [scalar_val_injective h1, ablob_injective h2,
    alloc.vec.Vec.ext _ _ (List.map_injective_iff.mpr hashList_injective h3), scalar_val_injective h4]

theorem assurancesError_injective : Function.Injective assurancesError := by
  intro a b h; cases a <;> cases b <;> first | rfl | (simp [assurancesError] at h)

theorem availAssignments_injective_of_sorted {ρ σ : List (Option jam_codec.AvailAssignment)}
    (hρ : RhoSorted ρ) (hσ : RhoSorted σ) (h : availAssignments ρ = availAssignments σ) : ρ = σ := by
  induction ρ generalizing σ with
  | nil => cases σ <;> simp_all [availAssignments]
  | cons x ρ ih =>
    cases σ with
    | nil => simp [availAssignments] at h
    | cons y σ =>
      simp only [availAssignments, List.map_cons, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have hxy : x = y := by
        cases x <;> cases y <;> simp at h1
        · rfl
        · rename_i a b
          rw [availAssignment_injective_of_sorted (hρ _ (by simp) a rfl) (hσ _ (by simp) b rfl) h1]
      rw [hxy, ih (fun o ho => hρ o (by simp [ho])) (fun o ho => hσ o (by simp [ho])) h2]

/-- The invariant on a Rust $\rho$ that `assurances_spec` assumes: every report carries the order
    invariants (`ReportSorted`, established by the `HashSet`/`HashDict` constructors) and its
    encoding fits in a `usize` (`hfit`, to be discharged at block-import assembly from the reports
    transition's `workReportTooBig` check). -/
def RhoInv (ρ : List (Option jam_codec.AvailAssignment)) : Prop :=
  ∀ o ∈ ρ, ∀ a, o = some a →
    ReportSorted a.guarantee.report ∧ (workReport a.guarantee.report).encode.length ≤ Usize.max

end Bridge
