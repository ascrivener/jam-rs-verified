import Spec.Assurances
import Spec.Reports

/-! # StateInv S1: ρ keeps $\mathsf{C}$ slots and pending reports keep at most $\mathsf{I}$ digests

`RhoBound params ρ`: $|\rho| = \mathsf{C}$, and every pending report has at most $\mathsf{I}$ digests
(`maxPackageItems`). It is carried through the three stages that touch ρ:
- disputes: `clearNonPositive_rhoBound` (ρ† is ρ with some cores cleared);
- assurances: `assurances_rhoBound` (ρ‡ is ρ† with some cores cleared), which also bounds the newly
  available reports **R** (`|R| ≤ C`, each with at most I digests: the accumulation's `ReportsBound`);
- guarantees: `guarantees_rhoBound` (ρ′ adds only reports that passed `checkReportShape`).

jam-lean side only (the Spec layer); part of the chain invariant `StateInv` (S1; S5 `stats` pending). -/

namespace Spec.StateInv

open JAM

/-- The per-report bounds `checkReportShape` enforces and the state needs: at most $\mathsf{I}$ digests
    (`ReportsBound`, `ReadyBound`) and at most $\mathsf{J}$ dependencies (S4a: a ready entry's
    dependency set). -/
def ReportOK (params : Params) (r : WorkReport) : Prop :=
  r.digests.length ≤ params.maxPackageItems ∧
    r.segmentRootLookup.size + r.context.prerequisites.size ≤ params.maxReportDeps

/-- The per-report bound on every pending report. -/
def DigestsOK (params : Params) (ρ : AvailAssignments) : Prop :=
  ∀ o ∈ ρ, ∀ a : AvailAssignment, o = some a → ReportOK params a.guarantee.report

/-- **S1**: $|\rho| = \mathsf{C}$, and every pending report meets `ReportOK`. -/
def RhoBound (params : Params) (ρ : AvailAssignments) : Prop :=
  ρ.length = params.coreCount ∧ DigestsOK params ρ

theorem getD_mem_or_none (ρ : AvailAssignments) (c : Nat) : ρ.getD c none ∈ ρ ∨ ρ.getD c none = none := by
  by_cases h : c < ρ.length
  · left; simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
    exact List.getElem_mem h
  · right; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : ρ.length ≤ c)]

theorem digestsOK_getD (params : Params) (ρ : AvailAssignments) (h : DigestsOK params ρ) (c : Nat)
    (a : AvailAssignment) (ha : ρ.getD c none = some a) :
    ReportOK params a.guarantee.report := by
  rcases getD_mem_or_none ρ c with hm | hn
  · exact h _ hm a ha
  · rw [hn] at ha; cases ha

/-! ## Disputes: ρ† = `clearNonPositive ρ v` -/

theorem clearNonPositive_rhoBound (params : Params) (ρ : AvailAssignments)
    (v : List (List UInt8 × Outcome)) (h : RhoBound params ρ) :
    RhoBound params (clearNonPositive ρ v) := by
  refine ⟨by simp [clearNonPositive, h.1], ?_⟩
  intro o ho a hoa
  simp only [clearNonPositive, List.mem_map] at ho
  obtain ⟨o0, ho0, rfl⟩ := ho
  rcases o0 with _ | a0
  · cases hoa
  · dsimp only at hoa
    split at hoa
    · cases hoa
    · cases hoa; exact h.2 _ ho0 _ rfl

/-! ## Assurances: ρ‡ and **R** -/

theorem availableReports_length (i : AssurancesInput) (ρ : AvailAssignments) (xs : List Assurance) :
    (Spec.Assurances.availableReports i ρ xs).length ≤ ρ.length := by
  unfold Spec.Assurances.availableReports
  have := List.length_filterMap_le (fun c =>
    if 3 * (xs.filter fun a => a.bitfield.getD c false).length > 2 * i.activeEd.length then
      (ρ.getD c none).map (·.guarantee.report) else none) (List.range ρ.length)
  simpa using this

theorem availableReports_digests (params : Params) (i : AssurancesInput) (ρ : AvailAssignments)
    (xs : List Assurance) (h : DigestsOK params ρ) :
    ∀ r ∈ Spec.Assurances.availableReports i ρ xs, ReportOK params r := by
  intro r hr
  simp only [Spec.Assurances.availableReports, List.mem_filterMap, List.mem_range] at hr
  obtain ⟨c, -, hc⟩ := hr
  split at hc
  · cases ha : ρ.getD c none with
    | none => rw [ha] at hc; cases hc
    | some a =>
      rw [ha] at hc; cases hc
      exact digestsOK_getD params ρ h c a ha
  · cases hc

theorem postRho_rhoBound (params : Params) (i : AssurancesInput) (ρ : AvailAssignments)
    (R : List WorkReport) (h : RhoBound params ρ) : RhoBound params (Spec.Assurances.postRho params i ρ R) := by
  refine ⟨by simp [Spec.Assurances.postRho, h.1], ?_⟩
  intro o ho a hoa
  simp only [Spec.Assurances.postRho, List.mem_map, List.mem_range] at ho
  obtain ⟨c, -, rfl⟩ := ho
  cases ha : ρ.getD c none with
  | none => rw [ha] at hoa; cases hoa
  | some p =>
    rw [ha] at hoa
    dsimp only at hoa
    split at hoa
    · cases hoa
    · cases hoa; exact digestsOK_getD params ρ h.2 c a ha

/-- **Assurances keep S1**, and bound **R**: $|\mathbf{R}| \le \mathsf{C}$ and each report of **R** meets
    `ReportOK` (so the accumulation's `ReportsBound`). -/
theorem assurances_rhoBound (params : Params) (crypto : Crypto) (i : AssurancesInput)
    (ρ : AvailAssignments) (xs : List Assurance) (R : List WorkReport) (ρ' : AvailAssignments)
    (h : assurances params crypto i ρ xs = .ok (R, ρ')) (hρ : RhoBound params ρ) :
    RhoBound params ρ' ∧ R.length ≤ params.coreCount ∧
      ∀ r ∈ R, ReportOK params r := by
  rw [Spec.Assurances.assurances_eq] at h
  split at h
  · cases h
  · cases h
    exact ⟨postRho_rhoBound params i ρ _ hρ, hρ.1 ▸ availableReports_length i ρ xs,
      availableReports_digests params i ρ xs hρ.2⟩

/-! ## Guarantees: ρ′ = `postRho ρ xs slot` -/

theorem checkReportShape_reportOK (params : Params) (r : WorkReport)
    (h : checkReportShape params r = .ok ()) : ReportOK params r := by
  unfold checkReportShape at h
  by_cases h1 : 1 ≤ r.digests.length ∧ r.digests.length ≤ params.maxPackageItems
  · by_cases h2 : r.segmentRootLookup.size + r.context.prerequisites.size ≤ params.maxReportDeps
    · exact ⟨h1.2, h2⟩
    · simp only [h1, h2] at h
      cases h
  · simp only [h1] at h
    cases h

/-- **Guarantees keep S1**: ρ′ keeps $|\rho|$ slots, and every report it adds passed `checkReportShape`. -/
theorem guarantees_rhoBound (params : Params) (crypto : Crypto) (i : ReportsInput) (δ : Accounts)
    (ρ : AvailAssignments) (xs : List Guarantee) (o : ReportsOutput)
    (h : guarantees params crypto i δ ρ xs = .ok o) (hρ : RhoBound params ρ) :
    RhoBound params o.assignments := by
  have hshape := Spec.Reports.guarantees_ok_shape params crypto i δ ρ xs o h
  rw [Spec.Reports.guarantees_eq] at h
  split at h; · cases h
  split at h; · cases h
  dsimp only at h
  split at h; · cases h
  split at h; · cases h
  cases h
  refine ⟨by simp [Spec.Reports.postRho, hρ.1], ?_⟩
  intro o ho a hoa
  simp only [Spec.Reports.postRho, List.mem_mapIdx] at ho
  obtain ⟨c, hc, rfl⟩ := ho
  split at hoa
  · rename_i g hg
    cases hoa
    exact checkReportShape_reportOK params _ (hshape g (List.mem_of_find?_eq_some hg))
  · exact hρ.2 _ (List.getElem_mem hc) a hoa

end Spec.StateInv
