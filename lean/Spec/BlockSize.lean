import JAM.Block
import JAM.Disputes
import Spec.JamCodec
import Spec.ByteArray

/-! # Sizes read off the block encoding

`preimages_size_le`: the preimages extrinsic's count plus total blob length is at most the length
of the extrinsic's encoding (each preimage encodes as $\mathcal{E}_4(s) \frown \updownarrow\mathbf{p}$). -/

namespace Spec.BlockSize

open JAM JAM.Codec

theorem flatten_map_length_ge {α : Type} (xs : List α) (e : α → List UInt8) (g : α → Nat)
    (h : ∀ x, g x ≤ (e x).length) : (xs.map g).sum ≤ (xs.map e).flatten.length := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append]; have := h a; omega

/-- $|\mathbf{E}_P| + \sum |\mathbf{p}| \leq |\mathcal{E}(\mathbf{E})|$. -/
theorem preimages_size_le (x : Extrinsic) :
    x.preimages.length + (x.preimages.map (·.blob.size)).sum ≤ x.encode.length := by
  have h1 : (x.preimages.map (fun p => 1 + p.blob.size)).sum ≤ (encodePreimages x.preimages).length := by
    unfold encodePreimages varSeq
    rw [List.length_append]
    refine Nat.le_trans (flatten_map_length_ge _ _ _ fun p => ?_) (Nat.le_add_left _ _)
    simp only [List.length_append, Spec.Codec.length_fixed, var]
    have : p.blob.toList.length = p.blob.size := by
      rw [Spec.toList_eq_data, Array.length_toList, ByteArray.size_data]
    omega
  have h2 : (x.preimages.map (fun p => 1 + p.blob.size)).sum =
      x.preimages.length + (x.preimages.map (·.blob.size)).sum := by
    induction x.preimages with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  have h3 : (encodePreimages x.preimages).length ≤ x.encode.length := by
    unfold Extrinsic.encode; simp only [List.length_append]; omega
  omega

/-- `orderedUniqByNat` through a map. -/
theorem orderedUniqByNat_map {α β : Type} (f : α → β) (key : β → Nat) (l : List α) :
    orderedUniqByNat key (l.map f) = orderedUniqByNat (fun x => key (f x)) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b rest =>
      simp only [List.map_cons, orderedUniqByNat] at ih ⊢
      rw [ih]

end Spec.BlockSize
