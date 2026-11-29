import Generated.JamCollections.Funs
import Bridge.Bytes
import Spec.JamCollections

/-! # The Rust collections read as Std's ordered maps and sets

`crates/jam-collections` holds a dictionary as a vector of entries in strictly ascending key order
(`SortedMap`) and a set as a strictly ascending vector (`SortedSet`). jam-lean holds them as
`Std.ExtTreeMap` and `Std.ExtTreeSet`. The bridges here read the former as the latter.

* **Key and value bridges** `bk : K → K'`, `bv : V → V'` are parameters: each instance (`u32 ↦ Nat`,
  `[u8; 32] ↦ List UInt8`) is a logic-free reading, proved injective below.
* **`sortedMap`, `sortedSet`** read through `ofList`. This is the ofList-under-invariant exception
  of CLAUDE.md: `ofList` forgets order and duplicates, so these bridges are injective only on values
  satisfying `MapInv`/`SetInv` (keys strictly ascending in `compare` of the bridged keys), which
  `sortedMap_injective` and `sortedSet_injective` prove. The invariant is established by `empty`,
  `from_sorted` and `from_vec` and preserved by every operation (`Refines/JamCollections.lean`). -/

open Aeneas Aeneas.Std

namespace Bridge.JamCollections

set_option linter.unusedSectionVars false

open jam_collections Spec.Collections

/-! ## Key bridges -/

/-- A service id (`u32`) as jam-lean's `Nat`. -/
def u32Nat (x : Std.U32) : Nat := x.val

theorem u32Nat_injective : Function.Injective u32Nat := by
  intro a b h
  simp only [u32Nat] at h
  exact UScalar.eq_of_val_eq h

/-- A 32-octet key (a Rust `[u8; 32]`, e.g. a hash) as jam-lean's octet sequence `List UInt8`. -/
def octets32 (a : Std.Array Std.U8 32#usize) : List UInt8 := a.val.map (fun b => UInt8.ofNat b.val)

theorem octets32_injective : Function.Injective octets32 := by
  intro a b h
  simp only [octets32] at h
  exact Std.Array.ext a b ((Bridge.map_ofNat_inj a.val b.val).mp h)

/-! ## Collection bridges -/

variable {K V K' V' : Type} [Ord K'] [BEq K'] [LawfulBEq K']
  [Std.TransCmp (compare : K' → K' → Ordering)] [Std.LawfulEqCmp (compare : K' → K' → Ordering)]

/-- An entry `k ↦ v` as a pair of bridged key and value. -/
def entry (bk : K → K') (bv : V → V') (e : Entry K V) : K' × V' := (bk e.key, bv e.value)

/-- The invariant of a `SortedMap`: its keys, bridged, are strictly ascending in `compare`. -/
def MapInv (bk : K → K') (m : SortedMap K V) : Prop := Asc (m.val.map (fun e => bk e.key))

/-- A Rust `SortedMap` as a `Std.ExtTreeMap` (read through `ofList`; see the module doc). -/
def sortedMap (bk : K → K') (bv : V → V') (m : SortedMap K V) : Std.ExtTreeMap K' V' :=
  Std.ExtTreeMap.ofList (m.val.map (entry bk bv))

/-- The invariant of a `SortedSet`: its elements, bridged, are strictly ascending in `compare`. -/
def SetInv (bk : K → K') (s : SortedSet K) : Prop := Asc (s.val.map bk)

/-- A Rust `SortedSet` as a `Std.ExtTreeSet` (read through `ofList`; see the module doc). -/
def sortedSet (bk : K → K') (s : SortedSet K) : Std.ExtTreeSet K' :=
  Std.ExtTreeSet.ofList (s.val.map bk)

theorem map_entry_fst (bk : K → K') (bv : V → V') (l : List (Entry K V)) :
    (l.map (entry bk bv)).map Prod.fst = l.map (fun e => bk e.key) := by
  simp [entry, Function.comp_def]

/-- On a map satisfying the invariant, the bridge lists exactly its entries, in order. -/
theorem sortedMap_toList (bk : K → K') (bv : V → V') (m : SortedMap K V) (h : MapInv bk m) :
    (sortedMap bk bv m).toList = m.val.map (entry bk bv) :=
  map_toList_ofList _ (by rw [map_entry_fst]; exact h)

/-- On a set satisfying the invariant, the bridge lists exactly its elements, in order. -/
theorem sortedSet_toList (bk : K → K') (s : SortedSet K) (h : SetInv bk s) :
    (sortedSet bk s).toList = s.val.map bk :=
  set_toList_ofList _ h

theorem entry_injective (bk : K → K') (bv : V → V') (hk : Function.Injective bk)
    (hv : Function.Injective bv) : Function.Injective (entry bk bv) := by
  rintro ⟨k₁, v₁⟩ ⟨k₂, v₂⟩ h
  simp only [entry, Prod.mk.injEq] at h
  rw [hk h.1, hv h.2]

/-- The map bridge is injective on maps satisfying the invariant, for injective key and value
    bridges. -/
theorem sortedMap_injective (bk : K → K') (bv : V → V') (hk : Function.Injective bk)
    (hv : Function.Injective bv) (m₁ m₂ : SortedMap K V) (h₁ : MapInv bk m₁) (h₂ : MapInv bk m₂)
    (h : sortedMap bk bv m₁ = sortedMap bk bv m₂) : m₁ = m₂ := by
  have := congrArg Std.ExtTreeMap.toList h
  rw [sortedMap_toList bk bv m₁ h₁, sortedMap_toList bk bv m₂ h₂] at this
  exact alloc.vec.Vec.ext m₁ m₂ (List.map_injective_iff.mpr (entry_injective bk bv hk hv) this)

/-- The set bridge is injective on sets satisfying the invariant, for an injective key bridge. -/
theorem sortedSet_injective (bk : K → K') (hk : Function.Injective bk) (s₁ s₂ : SortedSet K)
    (h₁ : SetInv bk s₁) (h₂ : SetInv bk s₂) (h : sortedSet bk s₁ = sortedSet bk s₂) : s₁ = s₂ := by
  have := congrArg Std.ExtTreeSet.toList h
  rw [sortedSet_toList bk s₁ h₁, sortedSet_toList bk s₂ h₂] at this
  exact alloc.vec.Vec.ext s₁ s₂ (List.map_injective_iff.mpr hk this)

end Bridge.JamCollections
