import Bridge.JamCollections

/-! # Sizes of bridged collections

Under the strictly-ascending invariant, a bridged `SortedMap` or `SortedSet` has as many entries as
the Rust vector: `ofList` drops nothing. -/

namespace Bridge.JamCollections

open Spec.Collections

variable {K V K' V' : Type} [Ord K'] [Std.TransOrd K']

theorem sortedMap_size (bk : K → K') (bv : V → V') (m : jam_collections.SortedMap K V) (h : MapInv bk m) :
    (sortedMap bk bv m).size = m.val.length := by
  unfold sortedMap
  rw [Std.ExtTreeMap.size_ofList, List.length_map]
  unfold MapInv Asc at h
  rw [List.pairwise_map] at h ⊢
  exact h.imp (fun hab => by simp only [entry]; rw [hab]; simp)

theorem sortedSet_size (bk : K → K') (s : jam_collections.SortedSet K) (h : SetInv bk s) :
    (sortedSet bk s).size = s.val.length := by
  unfold sortedSet
  rw [Std.ExtTreeSet.size_ofList, List.length_map]
  unfold SetInv Asc at h
  rw [List.pairwise_map] at h ⊢
  exact h.imp (fun hab => by rw [hab]; simp)

end Bridge.JamCollections
