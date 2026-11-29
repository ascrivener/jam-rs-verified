import Generated.JamHistory.Funs
import Bridge.JamCodec
import Bridge.JamCollections
import Bridge.Hash
import JAM.History

/-! # The history crate's types read as jam-lean's

Each bridge reads a Rust value field by field, computing nothing. A block's reported packages are a
`jam_collections::SortedMap`, read through `Bridge.sortedMap` (jam-lean's `ofList` of its entries),
which is injective under the map's strictly-ascending invariant `MapInv`; the map's API keeps it.

`KeccakRefines` is the hypothesis on the Keccak parameter: it never panics and returns jam-lean's
`JAM.Keccak.keccak256`. It has the same shape as `Bridge.HashRefines`; `keccakModel` (jam-lean's own
Keccak) satisfies it. (It moves to `jam-hash`'s `Bridge.KeccakRefines` when that crate lands.) -/

open Aeneas Aeneas.Std Result

namespace Bridge.History

open Bridge.JamCollections

/-- An MMR $[\![\mathbb{H}?]\!]$ as jam-lean's `MMR`, peak by peak. -/
def mmr (r : List (Option (Std.Array Std.U8 32#usize))) : JAM.MMR := r.map (Option.map hashList)

/-- A recent-block entry as jam-lean's `RecentBlock`, field by field. -/
def recentBlock (b : jam_history.RecentBlock) : JAM.RecentBlock where
  headerHash := hashList b.header_hash
  stateRoot := hashList b.state_root
  accRoot := hashList b.acc_root
  slot := b.slot.val
  reported := sortedMap octets32 octets32 b.reported

/-- A reported package as a pair of octet sequences. -/
def reported (r : jam_history.Reported) : List UInt8 × List UInt8 :=
  (hashList r.package, hashList r.segment_root)

/-- The history input, field by field. -/
def historyInput (i : jam_history.HistoryInput) : JAM.HistoryInput where
  headerHash := hashList i.header_hash
  parentStateRoot := hashList i.parent_state_root
  accRoot := hashList i.acc_root
  slot := i.slot.val
  reported := i.reported.val.map reported

/-- An accumulation output $(s, h)$. -/
def accOutput (o : jam_history.AccOutput) : Nat × List UInt8 := (o.service.val, hashList o.hash)

theorem hashList_eq_octets32 : hashList = octets32 := by
  funext h; simp [hashList, octets32]

theorem mmr_injective : Function.Injective mmr := by
  refine List.map_injective_iff.mpr ?_
  intro a b h
  cases a <;> cases b <;> simp_all [hashList_injective.eq_iff]

theorem reported_injective : Function.Injective reported := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [reported, Prod.mk.injEq] at h
  rw [hashList_injective h.1, hashList_injective h.2]

theorem accOutput_injective : Function.Injective accOutput := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [accOutput, Prod.mk.injEq] at h
  rw [scalar_val_injective h.1, hashList_injective h.2]

theorem historyInput_injective : Function.Injective historyInput := by
  rintro ⟨a1, a2, a3, a4, a5⟩ ⟨b1, b2, b3, b4, b5⟩ h
  simp only [historyInput, JAM.HistoryInput.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rw [hashList_injective h1, hashList_injective h2, hashList_injective h3, scalar_val_injective h4,
    alloc.vec.Vec.ext a5 b5 (List.map_injective_iff.mpr reported_injective h5)]

/-- `recentBlock` is injective on entries whose reported map carries its invariant. -/
theorem recentBlock_injective_of_inv {a b : jam_history.RecentBlock}
    (ha : MapInv octets32 a.reported) (hb : MapInv octets32 b.reported)
    (h : recentBlock a = recentBlock b) : a = b := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a
  obtain ⟨b1, b2, b3, b4, b5⟩ := b
  simp only [recentBlock, JAM.RecentBlock.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rw [hashList_injective h1, hashList_injective h2, hashList_injective h3, scalar_val_injective h4,
    sortedMap_injective octets32 octets32 octets32_injective octets32_injective a5 b5 ha hb h5]

/-- The hypothesis on a Rust Keccak parameter: on every input it returns, without panicking, the 32
    octets of `JAM.Keccak.keccak256`. -/
def KeccakRefines (f : Slice U8 → Result (Std.Array U8 32#usize)) : Prop :=
  ∀ m : Slice U8, ∃ b, f m = ok b ∧ byteArr b.val = JAM.Keccak.keccak256 (byteArr m.val)

theorem keccak256_size (m : ByteArray) : (JAM.Keccak.keccak256 m).size = 32 := by
  simp [JAM.Keccak.keccak256, JAM.Keccak.sponge256, ByteArray.size]

theorem length_u8s_keccak256 (m : ByteArray) : (u8s (JAM.Keccak.keccak256 m)).length = 32 := by
  rw [u8s, List.length_map, Array.length_toList, ByteArray.size_data, keccak256_size]

/-- A model Keccak parameter: jam-lean's $\mathcal{H}_K$ itself, as an Aeneas function. -/
def keccakModel (m : Slice U8) : Result (Std.Array U8 32#usize) :=
  ok (Std.Array.make 32#usize (u8s (JAM.Keccak.keccak256 (byteArr m.val)))
    (length_u8s_keccak256 _))

/-- `KeccakRefines` is satisfiable: the model satisfies it. -/
theorem keccakRefines_model : KeccakRefines keccakModel := fun m =>
  ⟨_, rfl, by simp [Std.Array.make, byteArr_u8s]⟩

end Bridge.History
