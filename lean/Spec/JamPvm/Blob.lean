import PVM.Blob
import Spec.ByteArray
import Spec.JamCodec
import Mathlib.Tactic

/-! # Characterisation of jam-lean's blob decoding (GP v0.8.1 §A.1, eq. `deblob`)

`Refines/JamPvm/Blob.lean` uses jam-lean's `Program.Blob.parse?` and `decodeBits?` only through these
lemmas, which restate them step by step in terms of `decodeNat?`, list slices and bits: the blob is
read as $\mathcal{E}(|\mathbf{j}|)$, $z$, $\mathcal{E}(|\mathbf{c}|)$, $\mathbf{j}$, $\mathbf{c}$ and the packed bitmask, in that order. -/

namespace Spec.Pvm

open PVM PVM.Program

/-- Bit `t` of a packed bit string, least-significant bit first (0 past the end). -/
def bitAt (bs : List UInt8) (t : Nat) : Bool := Num.bit (bs.getD (t / 8) 0).toNat (t % 8)

/-- $\mathcal{E}^{-1}$ of a bit string of length `n` (GP (C), "Bit Sequence Encoding"): exactly
    $\lceil n/8 \rceil$ octets, bits `0, …, n − 1` taken, the padding bits zero. -/
theorem decodeBits?_eq (bs : List UInt8) (n : Nat) :
    Blob.decodeBits? bs n =
      if bs.length ≠ (n + 7) / 8 then none
      else if ((List.range' n (8 * bs.length - n)).map (bitAt bs)).all (· == false) then
        some ((List.range n).map (bitAt bs)).toArray
      else none := by
  unfold Blob.decodeBits?
  split
  · rfl
  · rename_i hlen
    have hle : n ≤ 8 * bs.length := by omega
    have hget : ∀ t, (bs.toArray.getD (t / 8) 0) = bs.getD (t / 8) 0 := by
      intro t; simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
    simp only [hget]
    have hdrop : ((List.range (8 * bs.length)).map (fun i => Num.bit (bs.getD (i / 8) 0).toNat (i % 8))).drop n
        = (List.range' n (8 * bs.length - n)).map (bitAt bs) := by
      rw [← List.map_drop, List.range_eq_range', List.drop_range']; simp [bitAt, List.getD_eq_getElem?_getD]
    have htake : ((List.range (8 * bs.length)).map (fun i => Num.bit (bs.getD (i / 8) 0).toNat (i % 8))).take n
        = (List.range n).map (bitAt bs) := by
      rw [← List.map_take]; simp [List.take_range, hle, bitAt, List.getD_eq_getElem?_getD]
    rw [hdrop, htake]

/-- The jump table: `jLen` entries of `z` octets each, little-endian, from `pos`. -/
def jumpEntries (l : List UInt8) (pos jLen z : Nat) : List Nat :=
  (List.range jLen).map fun t => Num.decodeLE ((l.drop (pos + t * z)).take z)

/-- `parse?` step by step (GP v0.8.1 eq. `deblob`), on the octets `l`. -/
theorem parse?_ofList (l : List UInt8) :
    Blob.parse? ⟨l.toArray⟩ =
      match Blob.decodeNat? ⟨l.toArray⟩ 0 with
      | none => none
      | some (jLen, pos) =>
        if jLen > 2 ^ 24 then none else
        match l[pos]? with
        | none => none
        | some zb =>
          if zb.toNat > 4 then none else
          match Blob.decodeNat? ⟨l.toArray⟩ (pos + 1) with
          | none => none
          | some (cLen, pos2) =>
            if cLen > 2 ^ 25 then none else
            if l.length < pos2 + jLen * zb.toNat then none else
            if pos2 + jLen * zb.toNat + cLen ≤ l.length then
              (Blob.decodeBits? (l.drop (pos2 + jLen * zb.toNat + cLen)) cLen).map fun k =>
                { code := ⟨((l.drop (pos2 + jLen * zb.toNat)).take cLen).toArray⟩, mask := k,
                  jumpTable := (jumpEntries l pos2 jLen zb.toNat).toArray }
            else none := by
  unfold Blob.parse? Blob.slice?
  simp only [Spec.getElem?_ofList, Spec.size_ofList, Spec.extract_toList_ofList, Blob.maxJumpTableEntries,
    Blob.maxCodeSize, jumpEntries, Nat.add_sub_cancel_left]
  rcases h1 : Blob.decodeNat? ⟨l.toArray⟩ 0 with _ | ⟨jLen, pos⟩
  · rfl
  · simp only [Option.bind_eq_bind, Option.bind_some]
    by_cases hj : jLen > 2 ^ 24
    · simp only [hj, ite_true, Option.bind_none]
    · simp only [hj, ite_false, Option.bind_some, Option.bind_eq_bind]
      rcases h2 : l[pos]? with _ | zb
      · simp only [Option.map_none, Option.bind_none]
      · simp only [Option.map_some, Option.bind_some]
        by_cases hz : zb.toNat > 4
        · simp only [hz, ite_true, Option.bind_none]
        · simp only [hz, ite_false, Option.bind_some]
          rcases h3 : Blob.decodeNat? ⟨l.toArray⟩ (pos + 1) with _ | ⟨cLen, pos2⟩
          · simp only [Option.bind_none]
          · simp only [Option.bind_some]
            by_cases hc : cLen > 2 ^ 25
            · simp only [hc, ite_true, Option.bind_none]
            · simp only [hc, ite_false, Option.bind_some]
              by_cases hl : l.length < pos2 + jLen * zb.toNat
              · simp only [hl, ite_true, Option.bind_none]
              · simp only [hl, ite_false, Option.bind_some]
                by_cases hm : pos2 + jLen * zb.toNat + cLen ≤ l.length
                · simp only [hm, ite_true, Option.bind_some]
                  rw [List.take_of_length_le (by simp)]
                  cases Blob.decodeBits? (List.drop (pos2 + jLen * zb.toNat + cLen) l) cLen <;> simp
                · simp only [hm, ite_false, Option.bind_none]
/-- `decodeNat?` reads within the octets: the next offset is at most the size. -/
theorem decodeNat?_le {bs : ByteArray} {pos x q : Nat} (h : Blob.decodeNat? bs pos = some (x, q)) :
    q ≤ bs.size := by
  unfold Blob.decodeNat? at h
  cases hb : bs[pos]? with
  | none => simp [hb] at h
  | some b =>
    simp only [hb, Option.bind_eq_bind, Option.bind_some] at h
    unfold Blob.slice? at h
    split_ifs at h <;> simp_all <;> omega

/-- The jump table of a parsed blob has entries below $2^{32}$ (each is $\mathcal{E}_z^{-1}$ of $z \le 4$
    octets), so a `u32` holds each exactly. -/
theorem jumpEntries_lt (l : List UInt8) (pos jLen z : Nat) (hz : z ≤ 4) :
    ∀ x ∈ jumpEntries l pos jLen z, x < 2 ^ 32 := by
  intro x hx
  simp only [jumpEntries, List.mem_map] at hx
  obtain ⟨t, _, rfl⟩ := hx
  have h1 := Spec.Codec.decodeLE_lt ((l.drop (pos + t * z)).take z)
  have h2 : ((l.drop (pos + t * z)).take z).length ≤ 4 := by simp; omega
  calc _ < 256 ^ ((l.drop (pos + t * z)).take z).length := h1
    _ ≤ 256 ^ 4 := Nat.pow_le_pow_right (by decide) h2
    _ = 2 ^ 32 := by decide

/-- $\mathfrak{v}_{\text{inst}}$ (GP §A.1), as the conjunction of its four conditions. -/
theorem vInst_eq (P : Program) (i : Nat) :
    P.vInst i = (P.mask.size == P.code.size && decide (i < P.mask.size) && P.mask.getD i false &&
      (formatOf? (P.zeta i)).isSome) := rfl

end Spec.Pvm
