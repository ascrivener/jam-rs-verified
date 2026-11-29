import Generated.JamReports.Funs
import Bridge.JamAssurances
import Bridge.JamCollections
import Bridge.JamAccount
import Bridge.JamWork
import JAM.Reports

/-! # Reports crate bridges (`crates/jam-reports`)

Field-by-field and constructor-by-constructor translations to jam-lean's `JAM/Reports.lean` and
`JAM/History.lean` types. Hashes go through `octets32` (= `hashList`); sets and dictionaries through
jam-collections' `sortedSet`/`sortedMap`, injective under their order invariants. `reportsInput`
takes jam-lean's `lookupAnchorKnown` function `g` as given (it is a parameter of the transition,
not Rust data; `AnchorRefines` relates the Rust `LookupAnchor` instance to it). -/

open Aeneas Aeneas.Std Result

namespace Bridge

open Bridge.JamCollections

/-- A Rust `RecentBlock` as jam-lean's. -/
def recentBlock (y : jam_reports.RecentBlock) : JAM.RecentBlock where
  headerHash := octets32 y.header_hash
  stateRoot := octets32 y.state_root
  accRoot := octets32 y.acc_root
  slot := y.slot.val
  reported := sortedMap octets32 octets32 y.reported

/-- A Rust `ReportsInput` (and jam-lean's ancestor condition `g`) as jam-lean's. -/
def reportsInput (i : jam_reports.ReportsInput) (g : JAM.RefineContext → Bool) : JAM.ReportsInput where
  slot := i.slot.val
  activeEd := i.active_ed.val.map octets32
  previousEd := i.previous_ed.val.map octets32
  entropy2 := ablob i.entropy2
  entropy3 := ablob i.entropy3
  offenders := sortedSet octets32 i.offenders
  recent := i.recent.val.map recentBlock
  authPools := i.auth_pools.val.map (fun p => p.val.map octets32)
  known := sortedSet octets32 i.known
  lookupAnchorKnown := g

/-- The hypothesis on a Rust `LookupAnchor` instance (its `known`, translated by Aeneas as `f`): on
    every refinement context it returns, without panicking, jam-lean's `lookupAnchorKnown` (`g`) of the
    bridged context. -/
def AnchorRefines (f : jam_codec.RefineContext → Result Bool) (g : JAM.RefineContext → Bool) : Prop :=
  ∀ x, f x ⦃ b => b = g (refineContext x) ⦄

/-- A Rust `ReportsError` as jam-lean's. -/
def reportsError : jam_reports.ReportsError → JAM.ReportsError
  | .BadCoreIndex => .badCoreIndex
  | .FutureReportSlot => .futureReportSlot
  | .ReportEpochBeforeLast => .reportEpochBeforeLast
  | .InsufficientGuarantees => .insufficientGuarantees
  | .OutOfOrderGuarantee => .outOfOrderGuarantee
  | .NotSortedOrUniqueGuarantors => .notSortedOrUniqueGuarantors
  | .WrongAssignment => .wrongAssignment
  | .CoreEngaged => .coreEngaged
  | .AnchorNotRecent => .anchorNotRecent
  | .BadServiceId => .badServiceId
  | .BadCodeHash => .badCodeHash
  | .DependencyMissing => .dependencyMissing
  | .DuplicatePackage => .duplicatePackage
  | .BadStateRoot => .badStateRoot
  | .BadBeefyMmrRoot => .badBeefyMmrRoot
  | .CoreUnauthorized => .coreUnauthorized
  | .BadValidatorIndex => .badValidatorIndex
  | .WorkReportGasTooHigh => .workReportGasTooHigh
  | .ServiceItemGasTooLow => .serviceItemGasTooLow
  | .TooManyDependencies => .tooManyDependencies
  | .SegmentRootLookupInvalid => .segmentRootLookupInvalid
  | .BadSignature => .badSignature
  | .WorkReportTooBig => .workReportTooBig
  | .BannedValidator => .bannedValidator
  | .LookupAnchorNotRecent => .lookupAnchorNotRecent
  | .MissingWorkResults => .missingWorkResults
  | .BadAnchorSlot => .badAnchorSlot
  | .BadErasureShards => .badErasureShards
  | .RefineLoadTooHigh => .refineLoadTooHigh
  | .BadExportsCount => .badExportsCount
  | .BundleTooBig => .bundleTooBig
  | .AuthGasTooHigh => .authGasTooHigh

/-- A Rust `ReportsOutput` as jam-lean's. -/
def reportsOutput (o : jam_reports.ReportsOutput) : JAM.ReportsOutput where
  assignments := availAssignments o.assignments.val
  reporters := sortedSet octets32 o.reporters
  reported := sortedMap octets32 octets32 o.reported

/-- The Rust result of the transition as jam-lean's. -/
def reportsResult : core.result.Result jam_reports.ReportsOutput jam_reports.ReportsError →
    Except JAM.ReportsError JAM.ReportsOutput
  | .Ok o => .ok (reportsOutput o)
  | .Err e => .error (reportsError e)

theorem reportsError_injective : Function.Injective reportsError := by
  intro a b h; cases a <;> cases b <;> first | rfl | (simp [reportsError] at h)

theorem u32_ext' {x y : Std.U32} (h : x.val = y.val) : x = y := UScalar.eq_of_val_eq h

/-- `recentBlock` is injective on blocks whose reported map carries its order invariant. -/
theorem recentBlock_injective_of_inv {x y : jam_reports.RecentBlock} (hx : MapInv octets32 x.reported)
    (hy : MapInv octets32 y.reported) (h : recentBlock x = recentBlock y) : x = y := by
  obtain ⟨a1, b1, c1, d1, e1⟩ := x
  obtain ⟨a2, b2, c2, d2, e2⟩ := y
  simp only [recentBlock, JAM.RecentBlock.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only at hx hy
  rw [octets32_injective h1, octets32_injective h2, octets32_injective h3, u32_ext' h4,
    sortedMap_injective octets32 octets32 octets32_injective octets32_injective e1 e2 hx hy h5]

/-- `List.map f` is injective on lists of elements satisfying `P`, when `f` is injective on `P`. -/
theorem map_injective_on' {α β : Type} {f : α → β} (P : α → Prop)
    (hf : ∀ a b, P a → P b → f a = f b → a = b) :
    ∀ l₁ l₂ : List α, (∀ x ∈ l₁, P x) → (∀ x ∈ l₂, P x) → l₁.map f = l₂.map f → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: l₁, b :: l₂, h₁, h₂, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hf a b (h₁ a (by simp)) (h₂ b (by simp)) h.1,
      map_injective_on' P hf l₁ l₂ (fun x hx => h₁ x (by simp [hx])) (fun x hx => h₂ x (by simp [hx])) h.2]

/-- The order invariants of a `ReportsInput`'s collections (type invariants, established by
    jam-collections' checked constructors and the decoder). -/
def InputInv (i : jam_reports.ReportsInput) : Prop :=
  SetInv octets32 i.offenders ∧ SetInv octets32 i.known ∧ ∀ y ∈ i.recent.val, MapInv octets32 y.reported

/-- `reportsInput i g` is injective in `i` (for a fixed `g`), on inputs carrying their invariants. -/
theorem reportsInput_injective_of_inv {i j : jam_reports.ReportsInput} (g : JAM.RefineContext → Bool)
    (hi : InputInv i) (hj : InputInv j) (h : reportsInput i g = reportsInput j g) : i = j := by
  obtain ⟨s1, a1, p1, e21, e31, o1, r1, au1, k1⟩ := i
  obtain ⟨s2, a2, p2, e22, e32, o2, r2, au2, k2⟩ := j
  simp only [reportsInput, JAM.ReportsInput.mk.injEq] at h
  obtain ⟨hs, ha, hp, he2, he3, ho, hr, hau, hk, _⟩ := h
  simp only [InputInv] at hi hj
  have hau' : au1.val = au2.val := by
    apply List.map_injective_iff.mpr _ hau
    intro p q hpq
    exact alloc.vec.Vec.ext _ _ (List.map_injective_iff.mpr octets32_injective hpq)
  rw [u32_ext' hs, alloc.vec.Vec.ext _ _ (List.map_injective_iff.mpr octets32_injective ha),
    alloc.vec.Vec.ext _ _ (List.map_injective_iff.mpr octets32_injective hp), ablob_injective he2,
    ablob_injective he3, sortedSet_injective octets32 octets32_injective o1 o2 hi.1 hj.1 ho,
    alloc.vec.Vec.ext _ _ (map_injective_on' (fun y => MapInv octets32 y.reported)
      (fun a b ha hb e => recentBlock_injective_of_inv ha hb e) r1.val r2.val hi.2.2 hj.2.2 hr),
    alloc.vec.Vec.ext _ _ hau', sortedSet_injective octets32 octets32_injective k1 k2 hi.2.1 hj.2.1 hk]

/-- The order invariants of a `ReportsOutput`. -/
def OutputSorted (o : jam_reports.ReportsOutput) : Prop :=
  RhoSorted o.assignments.val ∧ SetInv octets32 o.reporters ∧ MapInv octets32 o.reported

/-- `reportsOutput` is injective on outputs carrying their invariants. -/
theorem reportsOutput_injective_of_inv {o p : jam_reports.ReportsOutput} (ho : OutputSorted o)
    (hp : OutputSorted p) (h : reportsOutput o = reportsOutput p) : o = p := by
  obtain ⟨a1, r1, d1⟩ := o
  obtain ⟨a2, r2, d2⟩ := p
  simp only [reportsOutput, JAM.ReportsOutput.mk.injEq] at h
  obtain ⟨ha, hr, hd⟩ := h
  simp only [OutputSorted] at ho hp
  rw [alloc.vec.Vec.ext _ _ (availAssignments_injective_of_sorted ho.1 hp.1 ha),
    sortedSet_injective octets32 octets32_injective r1 r2 ho.2.1 hp.2.1 hr,
    sortedMap_injective octets32 octets32 octets32_injective octets32_injective d1 d2 ho.2.2 hp.2.2 hd]

/-- `reportsResult` is injective on results whose outputs carry their invariants. -/
theorem reportsResult_injective_of_inv {r s : core.result.Result jam_reports.ReportsOutput jam_reports.ReportsError}
    (hr : ∀ o, r = .Ok o → OutputSorted o) (hs : ∀ o, s = .Ok o → OutputSorted o)
    (h : reportsResult r = reportsResult s) : r = s := by
  rcases r with o | e <;> rcases s with p | f <;> simp only [reportsResult, reduceCtorEq] at h
  · simp only [Except.ok.injEq] at h
    rw [reportsOutput_injective_of_inv (hr o rfl) (hs p rfl) h]
  · simp only [Except.error.injEq] at h
    rw [reportsError_injective h]

end Bridge
