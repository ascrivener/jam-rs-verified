import Bridge.JamBlock
import Bridge.JamDisputes
import Bridge.JamSafrole
import Bridge.JamAssurances
import Bridge.JamReports
import Bridge.JamPreimages
import Bridge.JamAccumulation

/-! # Block-import errors: `Bridge.Block.blockErrorOf` and `Lifts`

`blockErrorOf` maps a Rust `BlockError` to jam-lean's `JAM.BlockError`, constructor by
constructor, each payload through its component crate's error bridge. `Internal` (a Rust-only
failure: a statistics counter outside its width, or a set from an ascending set that is not
ascending) maps to `none`, never to a jam-lean error. `blockErrorOf_injective` holds outright.

`Lifts f r e` is the relation every block-import stage theorem states. The Rust result `r` is
either `Ok a`, in which case jam-lean returns `.ok (f a)`, or `Err x` for an `x` that `blockErrorOf`
maps to some `y`, in which case jam-lean returns `.error y`. So `Lifts` never holds of
`Err Internal`, and each stage theorem also proves `Internal` unreachable for that stage. -/

open Aeneas Aeneas.Std Result

namespace Bridge.Block

open Bridge jam_block.import

/-- A Rust block error as jam-lean's; `Internal` as `none`. -/
def blockErrorOf : BlockError → Option JAM.BlockError
  | .Header c => some (.header (headerMsg c))
  | .Disputes e => some (.disputes (disputesError e))
  | .Safrole e => some (.safrole (Bridge.JamSafrole.error e))
  | .Assurances e => some (.assurances (assurancesError e))
  | .Reports e => some (.reports (reportsError e))
  | .Preimages e => some (.preimages (preimageError e))
  | .Accumulation e => some (.accumulation (Bridge.Acc.accErrorOf e))
  | .Internal => none

theorem blockErrorOf_injective : Function.Injective blockErrorOf := by
  intro a b h
  cases a <;> cases b <;> simp only [blockErrorOf, Option.some.injEq, reduceCtorEq,
    JAM.BlockError.header.injEq, JAM.BlockError.disputes.injEq, JAM.BlockError.safrole.injEq,
    JAM.BlockError.assurances.injEq, JAM.BlockError.reports.injEq,
    JAM.BlockError.preimages.injEq, JAM.BlockError.accumulation.injEq] at h ⊢
  all_goals first
    | rfl
    | rw [headerMsg_injective h]
    | rw [disputesError_injective h]
    | rw [Bridge.JamSafrole.error_injective h]
    | rw [assurancesError_injective h]
    | rw [reportsError_injective h]
    | rw [preimageError_injective h]
    | rw [Bridge.Acc.accErrorOf_injective h]

/-- `blockErrorOf` never maps an error to `none` except `Internal`. -/
theorem blockErrorOf_eq_none {x : BlockError} : blockErrorOf x = none ↔ x = .Internal := by
  cases x <;> simp [blockErrorOf]

/-- The Rust stage result `r` is jam-lean's `e` through `f` (on success) and `blockErrorOf` (on
    failure). Never holds of `Err Internal`. -/
def Lifts {α β : Type} (f : α → β) : core.result.Result α BlockError → Except JAM.BlockError β → Prop
  | .Ok a, e => e = .ok (f a)
  | .Err x, e => ∃ y, blockErrorOf x = some y ∧ e = .error y

theorem Lifts.not_internal {α β : Type} {f : α → β} {e : Except JAM.BlockError β}
    (h : Lifts f (.Err .Internal) e) : False := by
  obtain ⟨y, hy, -⟩ := h
  simp [blockErrorOf] at hy

end Bridge.Block
