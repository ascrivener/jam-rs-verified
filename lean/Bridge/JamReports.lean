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

end Bridge
