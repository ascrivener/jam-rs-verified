import Refines.JamPvm.Blob
import Refines.JamPvm.Memory
import Spec.JamPvm.Init

/-! # Standard program initialisation: the Rust $Y$ refines jam-lean's (GP v0.8.1 §A.7)

`parse_std` decodes a standard program blob as jam-lean's `JamBlob.parseStd?` does, read through
`Bridge.Pvm.jamBlobOf`. `standard_init` builds the same PVM blob, registers and RAM as jam-lean's
`standardInit`, read through `byteArray`, `regsOf` and `memoryOf`, and its RAM carries `MemInv`. The
proofs use jam-lean only through `Spec/JamPvm/Init.lean`, `Spec/JamPvm/Memory.lean` and the memory
refinements. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamPvmInit

open jam_pvm jam_pvm.blob Bridge Bridge.Pvm Refines.JamPvmBlob

/-! ## Decoding -/

/-- Loop of `copy_range`: `v` gets the octets `b[pos + i .. pos + n)` appended. -/
theorem copy_range_loop_spec (b : Slice U8) (pos n : Usize) (v : alloc.vec.Vec U8) (i : Usize)
    (hb : pos.val + n.val ≤ b.val.length) (hi : i.val ≤ n.val)
    (hfit : v.length + (n.val - i.val) ≤ Usize.max) :
    copy_range_loop b pos n v i ⦃ r => r.val = v.val ++ ((b.val.drop (pos.val + i.val)).take (n.val - i.val)) ⦄ := by
  unfold copy_range_loop
  split
  · step as ⟨i1, i1_post⟩
    step as ⟨i2, i2_post⟩
    step with alloc.vec.Vec.push_spec v i2 (by scalar_tac) as ⟨v1, v1_post⟩
    step as ⟨i3, i3_post⟩
    step with copy_range_loop_spec b pos n v1 i3 hb (by scalar_tac) (by scalar_tac) as ⟨r, hr⟩
    rw [hr, v1_post]
    have hlen : pos.val + i.val < b.val.length := by scalar_tac
    rw [show n.val - i.val = (n.val - i3.val) + 1 by scalar_tac, List.drop_eq_getElem_cons hlen,
      List.take_succ_cons, i3_post, show pos.val + (i.val + 1) = pos.val + i.val + 1 by omega]
    simp_all
  · simp only [WP.spec_ok]
    have : n.val - i.val = 0 := by scalar_tac
    simp [this]
termination_by n.val - i.val
decreasing_by scalar_decr_tac

/-- `copy_range b pos n` is `b[pos .. pos + n)`. -/
theorem copy_range_spec (b : Slice U8) (pos n : Usize) (hb : pos.val + n.val ≤ b.val.length) :
    copy_range b pos n ⦃ r => r.val = (b.val.drop pos.val).take n.val ⦄ := by
  unfold copy_range
  have hU : b.val.length ≤ Usize.max := by scalar_tac
  step with copy_range_loop_spec b pos n (alloc.vec.Vec.new U8) 0#usize hb (by simp)
    (by simp; omega) as ⟨r, hr⟩
  simpa using hr

theorem le_drop (b : Slice U8) (base k n : Nat) :
    Spec.Pvm.le ((sbytes b).drop base) k n = PVM.Num.decodeLE (((sbytes b).drop (base + k)).take n) := by
  simp only [Spec.Pvm.le, List.drop_drop]

theorem slice_drop (b : Slice U8) (base k n : Nat) :
    (((sbytes b).drop base).drop k).take n = ((b.val.drop (base + k)).take n).map fun x => UInt8.ofNat x.val := by
  simp only [sbytes_def, List.drop_drop, List.map_drop, List.map_take]

theorem vec_byteArray (v : alloc.vec.Vec U8) (l : List UInt8)
    (h : v.val.map (fun x => UInt8.ofNat x.val) = l) :
    byteArray (alloc.vec.Vec.deref v) = ⟨l.toArray⟩ := by
  simp [byteArray, alloc.vec.Vec.deref, h]

/-- A cast of a value below $2^{32}$ to `usize` keeps it. -/
theorem cast_usize_val (x : U64) (h : x.val < 2 ^ 32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  rcases System.Platform.numBits_eq with h' | h' <;> simp [UScalarTy.numBits, h'] <;> omega

theorem decodeLE_take_lt (l : List UInt8) (n : Nat) (hn : n ≤ 4) :
    PVM.Num.decodeLE (l.take n) < 2 ^ (8 * n) := by
  have h1 := Spec.Codec.decodeLE_lt (l.take n)
  have h2 : (l.take n).length ≤ n := by simp
  calc _ < 256 ^ (l.take n).length := h1
    _ ≤ 256 ^ n := Nat.pow_le_pow_right (by decide) h2
    _ = 2 ^ (8 * n) := by rw [pow_mul]; norm_num

set_option maxHeartbeats 1000000 in
/-- The JAM blob at offset `base`: `parse_jam_blob b base` is jam-lean's `JamBlob.parse?` of the octets
    of `b` from `base`, read through `jamBlobOf`. -/
theorem parse_jam_blob_spec (b : Slice U8) (base : Usize) (hb : base.val ≤ b.val.length) :
    parse_jam_blob b base ⦃ r =>
      r.map jamBlobOf = PVM.JamBlob.parse? ⟨((sbytes b).drop base.val).toArray⟩ ⦄ := by
  unfold parse_jam_blob
  rw [Spec.Pvm.jamBlobParse?_ofList]
  have hL : ((sbytes b).drop base.val).length = b.val.length - base.val := by simp
  simp only [hL, le_drop]
  have hU := usize_ge
  have hbase : ¬ base > Slice.len b := by scalar_tac
  simp only [hbase, ite_false]
  step as ⟨i2, hi2⟩
  by_cases h11 : i2 < 11#usize
  · simp only [h11, ite_true, WP.spec_ok, Option.map_none]
    rw [if_pos (by scalar_tac)]
  · simp only [h11, ite_false]
    rw [if_neg (by scalar_tac)]
    step with decode_le_spec b base 3#usize (by simp) (by simp; scalar_tac) as ⟨i3, hi3⟩
    have hi3l := decodeLE_take_lt ((sbytes b).drop base.val) 3 (by norm_num)
    rw [← hi3] at hi3l
    step as ⟨o_len, ho⟩
    have hov : o_len.val = i3.val := by rw [ho]; exact cast_usize_val i3 (by omega)
    step as ⟨i4, hi4⟩
    step with decode_le_spec b i4 3#usize (by simp) (by simp; scalar_tac) as ⟨i5, hi5⟩
    have hi5l := decodeLE_take_lt ((sbytes b).drop i4.val) 3 (by norm_num)
    rw [← hi5] at hi5l
    step as ⟨w_len, hw⟩
    have hwv : w_len.val = i5.val := by rw [hw]; exact cast_usize_val i5 (by omega)
    step as ⟨i6, hi6⟩
    step with decode_le_spec b i6 2#usize (by simp) (by simp; scalar_tac) as ⟨i7, hi7⟩
    have hi7l := decodeLE_take_lt ((sbytes b).drop i6.val) 2 (by norm_num)
    rw [← hi7] at hi7l
    step as ⟨z, hz⟩
    have hzv : z.val = i7.val := by
      rw [hz, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
    step as ⟨i8, hi8⟩
    step with decode_le_spec b i8 3#usize (by simp) (by simp; scalar_tac) as ⟨i9, hi9⟩
    have hi9l := decodeLE_take_lt ((sbytes b).drop i8.val) 3 (by norm_num)
    rw [← hi9] at hi9l
    step as ⟨s, hs⟩
    have hsv : s.val = i9.val := by
      rw [hs, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
    step as ⟨pos, hpos⟩
    step as ⟨i11, hi11⟩
    simp only [hi4, hi6, hi8] at hi5 hi7 hi9
    simp only [Nat.add_zero]
    rw [← hi3, ← hi5, ← hi7, ← hi9]
    by_cases ho1 : i11 < o_len
    · simp only [ho1, ite_true, WP.spec_ok, Option.map_none]
      rw [if_pos (by scalar_tac)]
    · simp only [ho1, ite_false]
      rw [if_neg (by scalar_tac)]
      step with copy_range_spec b pos o_len (by scalar_tac) as ⟨ro, hro⟩
      step as ⟨pos1, hpos1⟩
      step as ⟨i13, hi13⟩
      by_cases hw1 : i13 < w_len
      · simp only [hw1, ite_true, WP.spec_ok, Option.map_none]
        rw [if_pos (by scalar_tac)]
      · simp only [hw1, ite_false]
        rw [if_neg (by scalar_tac)]
        step with copy_range_spec b pos1 w_len (by scalar_tac) as ⟨rw, hrw⟩
        step as ⟨pos2, hpos2⟩
        step as ⟨i15, hi15⟩
        by_cases h4 : i15 < 4#usize
        · simp only [h4, ite_true, WP.spec_ok, Option.map_none]
          rw [if_pos (by scalar_tac)]
        · simp only [h4, ite_false]
          rw [if_neg (by scalar_tac)]
          step with decode_le_spec b pos2 4#usize (by simp) (by simp; scalar_tac) as ⟨i16, hi16⟩
          have hi16l := decodeLE_take_lt ((sbytes b).drop pos2.val) 4 (by norm_num)
          rw [← hi16] at hi16l
          step as ⟨p_len, hp⟩
          have hpv : p_len.val = i16.val := by rw [hp]; exact cast_usize_val i16 (by omega)
          step as ⟨pos3, hpos3⟩
          step as ⟨i18, hi18⟩
          have hpos2v : pos2.val = base.val + (11 + i3.val + i5.val) := by scalar_tac
          rw [← hpos2v, ← hi16]
          by_cases hne : i18 ≠ p_len
          · simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, ite_true, WP.spec_ok, Option.map_none]
            rw [if_pos (by scalar_tac)]
          · have hne' : i18 = p_len := not_not.mp hne
            have hbf : (i18 != p_len) = false := by simp [hne']
            simp only [hbf, Bool.false_eq_true, ite_false]
            have hv : i18.val = p_len.val := by rw [hne']
            rw [if_neg (by scalar_tac)]
            step with copy_range_spec b pos3 p_len (by scalar_tac) as ⟨code, hcode⟩
            simp only [WP.spec_ok, Option.map_some, Option.some.injEq]
            simp only [jamBlobOf]
            congr 1
            all_goals first
              | (apply vec_byteArray; rw [hro, slice_drop, hpos, hov]; done)
              | (apply vec_byteArray; rw [hrw, slice_drop, hpos1, hpos, hov, hwv]; congr 3; omega)
              | (apply vec_byteArray; rw [hcode, slice_drop, hpos3, hpv]; congr 3; omega)
              | (rw [hzv, hi7])
              | (rw [hsv, hi9])

/-- **Decoding a standard program blob** (GP v0.8.1 eq. `jamblobformat`): `parse_std b` is jam-lean's
    `JamBlob.parseStd?` of the octets, read through `jamBlobOf`. Every check of the encoding is inside
    the equality. -/
theorem parse_std_spec (b : Slice U8) :
    parse_std b ⦃ r => r.map jamBlobOf = PVM.JamBlob.parseStd? (byteArray b) ⦄ := by
  unfold parse_std
  rw [byteArray_eq, Spec.Pvm.parseStd?_eq, Spec.Pvm.skipMetadata?_ofList]
  step with decode_nat_spec b 0#usize as ⟨o, ho⟩
  rw [blob_eq] at ho
  rcases o with _ | ⟨m_len, pos⟩
  · simp only [Option.map_none] at ho
    rw [← ho]; simp
  · simp only [Option.map_some] at ho
    rw [← ho]
    have hpos : pos.val ≤ b.val.length := by
      have := Spec.Pvm.decodeNat?_le ho.symm; simpa [sbytes] using this
    simp only [Spec.size_ofList, sbytes_def, List.length_map]
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have hi2v : i2.val = i1.val := by
      rw [hi2, UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
      have := i1.hBounds
      rcases System.Platform.numBits_eq with h' | h' <;> simp_all [UScalarTy.numBits] <;> omega
    by_cases hm : i2 < m_len
    · simp only [hm, ite_true, WP.spec_ok, Option.map_none]
      rw [if_pos (by scalar_tac)]; rfl
    · simp only [hm, ite_false]
      rw [if_neg (by scalar_tac), Option.bind_some]
      step as ⟨i3, hi3⟩
      have hi3v : i3.val = m_len.val := by
        rw [hi3, UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
        have := i1.hBounds
        rcases System.Platform.numBits_eq with h' | h' <;> simp_all [UScalarTy.numBits] <;> scalar_tac
      step as ⟨i4, hi4⟩
      step with parse_jam_blob_spec b i4 (by scalar_tac) as ⟨r, hr⟩
      rw [hr, hi4, hi3v]
      simp only [sbytes_def]

end Refines.JamPvmInit
