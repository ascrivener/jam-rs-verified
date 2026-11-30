import Generated.JamBlock.Funs
import Bridge.JamCodec
import Bridge.JamCollections
import Bridge.JamAccount
import JAM.BlockImport

/-! # Block-import crate bridges (`crates/jam-block`)

Constructor-by-constructor and field-by-field translations to jam-lean's `JAM/BlockImport.lean`
types, each proved injective.

* `headerMsg`: a Rust `HeaderCheck` as the message jam-lean's `BlockError.header` carries. Each
  variant maps to one fixed string literal, copied from `JAM.importBlockWith`; the eight literals are
  distinct, so the map is injective (`headerMsg_injective`, by `decide`).
* `importTrace`: reports through jam-codec's `workReport`, the root through `octets32`. -/

open Aeneas Aeneas.Std Result

namespace Bridge.Block

open Bridge Bridge.JamCollections

/-- A failed header check as jam-lean's message for it (the literals of `JAM.importBlockWith`). -/
def headerMsg : jam_block.HeaderCheck → String
  | .Parent => "H_P is not the parent header's hash"
  | .PriorStateRoot => "H_R ≠ M_σ(σ)"
  | .ExtrinsicHash => "H_X does not commit to the extrinsic"
  | .OffendersMark => "H_O is not the offenders marker"
  | .EpochMark => "H_E is not the epoch marker"
  | .WinnersMark => "H_W is not the winning-tickets marker"
  | .AuthorIndex => "H_I is not an index of κ'"
  | .Seal => "the seal or the entropy source is invalid"

theorem headerMsg_injective : Function.Injective headerMsg := by
  intro a b h
  cases a <;> cases b <;> first | rfl | (simp only [headerMsg] at h; exact absurd h (by decide))

/-- A Rust `ImportTrace` as jam-lean's. -/
def importTrace (t : jam_block.ImportTrace) : JAM.ImportTrace where
  available := t.available.val.map workReport
  accRoot := octets32 t.acc_root

/-- The order invariants under which `workReport` is injective (jam-codec's
    `workReport_injective_of_sorted`): the prerequisite set and the segment-root lookup are strictly
    ascending. -/
def ReportSorted (r : jam_codec.WorkReport) : Prop :=
  (r.context.prerequisites.val.map hashList).Pairwise (fun a b => compare a b = .lt) ∧
    (r.segment_root_lookup.val.map hashPair).Pairwise (fun a b => compare a.1 b.1 = .lt)

/-- `importTrace` is injective on traces whose reports carry `ReportSorted`. -/
theorem importTrace_injective_of_sorted {t u : jam_block.ImportTrace}
    (ht : ∀ r ∈ t.available.val, ReportSorted r) (hu : ∀ r ∈ u.available.val, ReportSorted r)
    (h : importTrace t = importTrace u) : t = u := by
  obtain ⟨a, r⟩ := t
  obtain ⟨b, s⟩ := u
  simp only [importTrace, JAM.ImportTrace.mk.injEq] at h
  have hav : a.val = b.val :=
    Bridge.Account.map_injective_on ReportSorted
      (fun x y hx hy hxy => workReport_injective_of_sorted hx.1 hy.1 hx.2 hy.2 hxy) _ _ ht hu h.1
  rw [alloc.vec.Vec.ext _ _ hav, octets32_injective h.2]

end Bridge.Block
