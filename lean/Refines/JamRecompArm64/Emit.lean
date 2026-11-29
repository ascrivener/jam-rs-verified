import Refines.JamRecompArm64.Layout

/-! # The compiler's emit pass: the code bytes

`push_insts code xs` appends the little-endian bytes of each instruction's encoding
(`bytesOf`). -/

namespace Refines.JamRecompArm64.Lay

open Aeneas Aeneas.Std Result WP jam_recomp_arm64

/-- The bytes of a list of instructions (`bytesOf` on a list). -/
noncomputable def listBytes (l : List encode.Inst) : List (BitVec 8) :=
  l.flatMap fun x => leBytes (okOr (encode.encode x) 0#u32).bv

theorem bytesOf_eq (xs : alloc.vec.Vec encode.Inst) : bytesOf xs = listBytes xs.val := rfl

theorem and255 (a : Nat) : a &&& 255 = a % 256 := Nat.and_two_pow_sub_one_eq_mod a 8

theorem push_insts_loop_spec (code : alloc.vec.Vec U8) (xs : alloc.vec.Vec encode.Inst) (k : Usize)
    (hfit : code.length + 4 * (xs.length - k.val) ≤ Usize.max) :
    compile.push_insts_loop code xs k ⦃ r =>
      r.val.map (·.bv) = code.val.map (·.bv) ++ listBytes (xs.val.drop k.val) ⦄ := by
  unfold compile.push_insts_loop
  dsimp only
  split
  · rw [alloc.vec.Vec.index_slice_index]
    apply spec_bind (alloc.vec.Vec.index_usize_spec xs k (by scalar_tac))
    intro x hx
    obtain ⟨w, hw⟩ := encode_ok x
    rw [hw]; simp only [bind_ok]
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step with alloc.vec.Vec.push_spec code i3 (by scalar_tac) as ⟨c1, hc1⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    step with alloc.vec.Vec.push_spec c1 i6 (by scalar_tac) as ⟨c2, hc2⟩
    step as ⟨i7, hi7⟩
    step as ⟨i8, hi8⟩
    step as ⟨i9, hi9⟩
    step with alloc.vec.Vec.push_spec c2 i9 (by scalar_tac) as ⟨c3, hc3⟩
    step as ⟨i10, hi10⟩
    step as ⟨i11, hi11⟩
    step as ⟨i12, hi12⟩
    step with alloc.vec.Vec.push_spec c3 i12 (by scalar_tac) as ⟨c4, hc4⟩
    step as ⟨k1, hk1⟩
    step with push_insts_loop_spec c4 xs k1 (by scalar_tac) as ⟨r, hr⟩
    have hlt : k.val < xs.val.length := by scalar_tac
    rw [hr, hc4, hc3, hc2, hc1, hk1, List.drop_eq_getElem_cons hlt, ← hx]
    simp only [listBytes, List.flatMap_cons]
    rw [hw, okOr_ok]
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, leBytes,
      List.cons_append, List.nil_append]
    rw [hi3, hi6, hi9, hi12]
    refine congrArg _ ?_
    refine List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_,
      List.cons_eq_cons.mpr ⟨?_, rfl⟩⟩⟩⟩
    all_goals
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.extractLsb'_toNat]
      show (UScalar.cast .U8 _).val = w.val >>> _ % 2 ^ 8
      rw [UScalar.cast_val_eq]
    · rw [hi2, UScalar.val_and]; simp [and255]
    · rw [hi5, UScalar.val_and, hi4]; simp [and255]
    · rw [hi8, UScalar.val_and, hi7]; simp [and255]
    · rw [hi11, UScalar.val_and, hi10]; simp [and255]
  · simp only [WP.spec_ok]
    have : xs.val.length ≤ k.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this, listBytes]
termination_by xs.val.length - k.val
decreasing_by all_goals scalar_decr_tac

theorem push_insts_spec (code : alloc.vec.Vec U8) (xs : alloc.vec.Vec encode.Inst)
    (hfit : code.length + 4 * xs.length ≤ Usize.max) :
    compile.push_insts code xs ⦃ r => r.val.map (·.bv) = code.val.map (·.bv) ++ bytesOf xs ⦄ := by
  unfold compile.push_insts
  apply spec_mono (push_insts_loop_spec code xs 0#usize (by simpa using hfit))
  intro r hr; simpa [bytesOf_eq] using hr

theorem listBytes_length (l : List encode.Inst) : (listBytes l).length = 4 * l.length := by
  induction l with
  | nil => simp [listBytes]
  | cons x l ih =>
    simp only [listBytes, List.flatMap_cons, List.length_append] at *
    simp [leBytes, ih]; omega

end Refines.JamRecompArm64.Lay
