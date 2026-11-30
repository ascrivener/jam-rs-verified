import Generated.JamDisputes.Funs
import Bridge.JamAssurances
import Bridge.JamCollections
import JAM.Disputes

/-! # Disputes crate bridges (`crates/jam-disputes`)

Field-by-field and constructor-by-constructor translations to jam-lean's `JAM/Disputes.lean` types.
The state's four sets read through jam-collections' `sortedSet` (the ofList-under-invariant
exception: injective under `SetInv`, which the transition preserves); the rest are plain and
injective outright, the output under the sets' invariant and the reports' order invariant. -/

open Aeneas Aeneas.Std Result

namespace Bridge

open Bridge.JamCollections

/-- The 32 octets of a hash, as `hashList` and as jam-collections' `octets32`: the same list. -/
theorem Disputes.hashList_eq_octets32 : hashList = octets32 := by
  funext h; simp [hashList, octets32]

/-- What the Rust transition reads besides $\psi$, $\rho$ and $\mathbf{E}_D$, as jam-lean's
    `DisputesInput`: $\tau$ and the active and previous validators' Ed25519 keys. -/
def disputesInput (slot : Std.U32) (activeEd previousEd : Slice (Std.Array Std.U8 32#usize)) :
    JAM.DisputesInput where
  slot := slot.val
  activeEd := activeEd.val.map hashList
  previousEd := previousEd.val.map hashList

/-- A Rust $\psi$ as jam-lean's: each set through `sortedSet octets32`. -/
def disputesState (s : jam_disputes.DisputesState) : JAM.DisputesState where
  good := sortedSet octets32 s.good
  bad := sortedSet octets32 s.bad
  wonky := sortedSet octets32 s.wonky
  offenders := sortedSet octets32 s.offenders

/-- The invariant of a Rust $\psi$: each set strictly ascending (jam-collections' `SetInv`). -/
def StateInv (s : jam_disputes.DisputesState) : Prop :=
  SetInv octets32 s.good ∧ SetInv octets32 s.bad ∧ SetInv octets32 s.wonky ∧
    SetInv octets32 s.offenders

/-- Room for the transition's insertions in each set: at most 16 verdicts go into each of
    $\psi_G$, $\psi_B$, $\psi_W$, and at most 16 culprits and 16 faults into $\psi_O$. -/
def StateCap (s : jam_disputes.DisputesState) : Prop :=
  s.good.val.length + 16 ≤ Usize.max ∧ s.bad.val.length + 16 ≤ Usize.max ∧
    s.wonky.val.length + 16 ≤ Usize.max ∧ s.offenders.val.length + 32 ≤ Usize.max

/-- A Rust `DisputesError` as jam-lean's. -/
def disputesError : jam_disputes.DisputesError → JAM.DisputesError
  | .AlreadyJudged => .alreadyJudged
  | .BadVoteSplit => .badVoteSplit
  | .VerdictsNotSortedUnique => .verdictsNotSortedUnique
  | .JudgementsNotSortedUnique => .judgementsNotSortedUnique
  | .CulpritsNotSortedUnique => .culpritsNotSortedUnique
  | .FaultsNotSortedUnique => .faultsNotSortedUnique
  | .NotEnoughFaults => .notEnoughFaults
  | .CulpritsVerdictNotBad => .culpritsVerdictNotBad
  | .FaultVerdictWrong => .faultVerdictWrong
  | .OffenderAlreadyReported => .offenderAlreadyReported
  | .BadJudgementAge => .badJudgementAge
  | .BadValidatorIndex => .badValidatorIndex
  | .BadSignature => .badSignature
  | .BadGuarantorKey => .badGuarantorKey
  | .BadAuditorKey => .badAuditorKey
  | .BadVotesCount => .badVotesCount
  | .TooManyVerdicts => .tooManyVerdicts
  | .TooManyCulprits => .tooManyCulprits
  | .TooManyFaults => .tooManyFaults

/-- A Rust `Outcome` as jam-lean's. -/
def outcome : jam_disputes.Outcome → JAM.Outcome
  | .Good => .good
  | .Bad => .bad
  | .Wonky => .wonky

/-- An entry $(r, o)$ of the Rust $\mathbf{v}$ as jam-lean's. -/
def verdictEntry (p : Std.Array Std.U8 32#usize × jam_disputes.Outcome) : List UInt8 × JAM.Outcome :=
  (hashList p.1, outcome p.2)

/-- A Rust `DisputesOutput` as jam-lean's: $\psi'$, $\rho^\ddagger$ and $\mathbf{H}_O$. -/
def disputesOutput (o : jam_disputes.DisputesOutput) : JAM.DisputesOutput where
  state := disputesState o.state
  assignments := availAssignments o.assignments.val
  offendersMark := o.offenders_mark.val.map hashList

/-- A Rust unit result of one of the checks as jam-lean's. -/
def disputesUnit : core.result.Result Unit jam_disputes.DisputesError → Except JAM.DisputesError Unit
  | .Ok () => .ok ()
  | .Err e => .error (disputesError e)

/-- The Rust result of the transition as jam-lean's. -/
def disputesResult :
    core.result.Result jam_disputes.DisputesOutput jam_disputes.DisputesError →
    Except JAM.DisputesError JAM.DisputesOutput
  | .Ok o => .ok (disputesOutput o)
  | .Err e => .error (disputesError e)

theorem disputesInput_injective {s₁ s₂ : Std.U32} {a₁ a₂ p₁ p₂ : Slice (Std.Array Std.U8 32#usize)}
    (h : disputesInput s₁ a₁ p₁ = disputesInput s₂ a₂ p₂) : s₁ = s₂ ∧ a₁ = a₂ ∧ p₁ = p₂ := by
  simp only [disputesInput, JAM.DisputesInput.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨scalar_val_injective h1, ?_, ?_⟩
  · exact Slice.ext _ _ (List.map_injective_iff.mpr hashList_injective h2)
  · exact Slice.ext _ _ (List.map_injective_iff.mpr hashList_injective h3)

theorem disputesState_injective_of_inv {s t : jam_disputes.DisputesState} (hs : StateInv s)
    (ht : StateInv t) (h : disputesState s = disputesState t) : s = t := by
  obtain ⟨_, _, _, _⟩ := s
  obtain ⟨_, _, _, _⟩ := t
  simp only [disputesState, JAM.DisputesState.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [StateInv] at hs ht
  rw [sortedSet_injective _ octets32_injective _ _ hs.1 ht.1 h1,
    sortedSet_injective _ octets32_injective _ _ hs.2.1 ht.2.1 h2,
    sortedSet_injective _ octets32_injective _ _ hs.2.2.1 ht.2.2.1 h3,
    sortedSet_injective _ octets32_injective _ _ hs.2.2.2 ht.2.2.2 h4]

theorem disputesError_injective : Function.Injective disputesError := by
  intro a b h; cases a <;> cases b <;> first | rfl | (simp [disputesError] at h)

theorem outcome_injective : Function.Injective outcome := by
  intro a b h; cases a <;> cases b <;> first | rfl | (simp [outcome] at h)

theorem verdictEntry_injective : Function.Injective verdictEntry := by
  rintro ⟨_, _⟩ ⟨_, _⟩ h
  simp only [verdictEntry, Prod.mk.injEq] at h
  rw [hashList_injective h.1, outcome_injective h.2]

theorem disputesOutput_injective_of_inv {o p : jam_disputes.DisputesOutput}
    (ho : StateInv o.state) (hp : StateInv p.state) (hρo : RhoSorted o.assignments.val)
    (hρp : RhoSorted p.assignments.val) (h : disputesOutput o = disputesOutput p) : o = p := by
  obtain ⟨_, _, _⟩ := o
  obtain ⟨_, _, _⟩ := p
  simp only [disputesOutput, JAM.DisputesOutput.mk.injEq] at h
  simp only at ho hp hρo hρp
  obtain ⟨h1, h2, h3⟩ := h
  rw [disputesState_injective_of_inv ho hp h1,
    alloc.vec.Vec.ext _ _ (availAssignments_injective_of_sorted hρo hρp h2),
    alloc.vec.Vec.ext _ _ (List.map_injective_iff.mpr hashList_injective h3)]

theorem disputesUnit_injective : Function.Injective disputesUnit := by
  rintro (⟨⟩ | a) (⟨⟩ | b) h <;> simp only [disputesUnit, reduceCtorEq, Except.error.injEq] at h
  · rfl
  · rw [disputesError_injective h]

theorem disputesResult_injective_of_inv {r s : core.result.Result jam_disputes.DisputesOutput jam_disputes.DisputesError}
    (hr : ∀ o, r = .Ok o → StateInv o.state ∧ RhoSorted o.assignments.val)
    (hs : ∀ o, s = .Ok o → StateInv o.state ∧ RhoSorted o.assignments.val)
    (h : disputesResult r = disputesResult s) : r = s := by
  rcases r with o | a <;> rcases s with p | b <;>
    simp only [disputesResult, reduceCtorEq, Except.ok.injEq, Except.error.injEq] at h
  · have ⟨h1, h2⟩ := hr o rfl
    have ⟨h3, h4⟩ := hs p rfl
    rw [disputesOutput_injective_of_inv h1 h3 h2 h4 h]
  · rw [disputesError_injective h]

end Bridge
