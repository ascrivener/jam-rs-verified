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
open Refines.JamCodec (decode_le_spec decode_nat_spec)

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

theorem decodeLE_take_lt (l : List UInt8) (n : Nat) (_hn : n ≤ 4) :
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

/-! ## Building the RAM -/

open Refines.JamPvm in
/-- Loop of `set_pages`: after pages `first, …, first + k − 1`, the page map is jam-lean's `setPages`.
    The pages are below $2^{20}$, so each page's address `(first + k) * 4096` fits in `u32`. -/
theorem set_pages_loop_spec (m : memory.Memory) (first count : U32) (acc : memory.Perm) (k : U32)
    (μ0 : PVM.Memory) (hinv : MemInv m) (hk : k.val ≤ count.val)
    (hfc : first.val + count.val ≤ 2 ^ 20)
    (hm : memoryOf m = μ0.setPages first.val k.val (permOf acc)) :
    set_pages_loop m first count acc k ⦃ m' =>
      MemInv m' ∧ memoryOf m' = μ0.setPages first.val count.val (permOf acc) ⦄ := by
  unfold set_pages_loop
  split
  · step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    · simp only [memory.PAGE_SIZE]; scalar_tac
    step with set_page_spec m i1 acc hinv as ⟨m1, hm1i, hm1⟩
    step as ⟨k1, hk1⟩
    apply set_pages_loop_spec m1 first count acc k1 μ0 hm1i (by scalar_tac) hfc
    have hpage : i1.val / 4096 = first.val + k.val := by
      simp only [memory.PAGE_SIZE] at hi1; rw [hi1, hi]; simp
    rw [hm1, hm, hk1, hpage, Spec.Pvm.setPages_succ_one μ0 first.val k.val]
  · have : k.val = count.val := by scalar_tac
    simp only [WP.spec_ok]
    exact ⟨hinv, by rw [hm, this]⟩
termination_by count.val - k.val
decreasing_by scalar_decr_tac

open Refines.JamPvm in
theorem set_pages_spec (m : memory.Memory) (first count : U32) (acc : memory.Perm)
    (hinv : MemInv m) (hfc : first.val + count.val ≤ 2 ^ 20) :
    set_pages m first count acc ⦃ m' =>
      MemInv m' ∧ memoryOf m' = (memoryOf m).setPages first.val count.val (permOf acc) ⦄ :=
  set_pages_loop_spec m first count acc 0#u32 (memoryOf m) hinv (by simp) hfc
    (by simp [Spec.Pvm.setPages_zero])

open Refines.JamPvm in
/-- Loop of `write_bytes`: after `k` octets, the RAM is jam-lean's `writeN` of the first `k`. -/
theorem write_bytes_loop_spec (m : memory.Memory) (a : U32) (bs : Slice U8) (k : Usize)
    (μ0 : PVM.Memory) (hinv : MemInv m) (hk : k.val ≤ bs.val.length)
    (hm : memoryOf m = μ0.writeN a.val ((sbytes bs).take k.val)) :
    write_bytes_loop m a bs k ⦃ m' => MemInv m' ∧ memoryOf m' = μ0.writeN a.val (sbytes bs) ⦄ := by
  unfold write_bytes_loop
  dsimp only
  split
  · step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step with write_spec m i2 i3 hinv as ⟨m1, hm1i, hm1⟩
    step as ⟨k1, hk1⟩
    apply write_bytes_loop_spec m1 a bs k1 μ0 hm1i (by scalar_tac)
    have hkl : k.val < (sbytes bs).length := by simp; scalar_tac
    rw [hm1, hm, hk1, List.take_succ_eq_append_getElem hkl, Spec.Pvm.writeN_append,
      Spec.Pvm.writeN_cons, Spec.Pvm.writeN_nil, List.length_take, Nat.min_eq_left (by omega)]
    have hi2v : i2.val = (a.val + k.val) % 2 ^ 32 := by rw [hi2, hi1]; exact addr_val a k
    rw [hi2v, Spec.Pvm.write_mod]
    congr 1
    simp [byte, sbytes, hi3]
  · have : k.val = bs.val.length := by scalar_tac
    simp only [WP.spec_ok]
    refine ⟨hinv, ?_⟩
    rw [hm, this, List.take_of_length_le (by simp)]
termination_by bs.val.length - k.val
decreasing_by scalar_decr_tac

open Refines.JamPvm in
theorem write_bytes_spec (m : memory.Memory) (a : U32) (bs : Slice U8)
    (hinv : MemInv m) :
    write_bytes m a bs ⦃ m' => MemInv m' ∧ memoryOf m' = (memoryOf m).writeN a.val (sbytes bs) ⦄ :=
  write_bytes_loop_spec m a bs 0#usize (memoryOf m) hinv (by simp) (by simp [Spec.Pvm.writeN_nil])

theorem round_page_spec (x : U64) (h : x.val < 2 ^ 40) :
    round_page x ⦃ r => r.val = PVM.roundPage x.val ⦄ := by
  unfold round_page
  step*
  rw [Spec.Pvm.roundPage_eq]; scalar_tac

theorem round_zone_spec (x : U64) (h : x.val < 2 ^ 40) :
    round_zone x ⦃ r => r.val = PVM.roundZone x.val ⦄ := by
  unfold round_zone
  simp only [ZONE_SIZE]
  step*
  rw [Spec.Pvm.roundZone_eq]; scalar_tac

/-! ## $Y$ -/

theorem jamBlobOf_sizes (jb : blob.JamBlob) :
    (jamBlobOf jb).ro.size = jb.ro.length ∧ (jamBlobOf jb).rw.size = jb.rw.length ∧
      (jamBlobOf jb).heapPages = jb.heap_pages.val ∧ (jamBlobOf jb).stackSize = jb.stack_size.val := by
  simp [jamBlobOf, byteArray_size, alloc.vec.Vec.deref, Slice.length, alloc.vec.Vec.length]

theorem byteArray_toList (s : Slice U8) : (byteArray s).toList = sbytes s := by
  rw [byteArray_eq, Spec.toList_ofList]

theorem roundZone_le (x : Nat) : PVM.roundZone x ≤ x + 65535 ∧ x ≤ PVM.roundZone x := by
  rw [Spec.Pvm.roundZone_eq]; omega

theorem roundPage_le (x : Nat) : PVM.roundPage x ≤ x + 4095 ∧ x ≤ PVM.roundPage x ∧ PVM.roundPage x % 4096 = 0 := by
  rw [Spec.Pvm.roundPage_eq]; omega

theorem cast_u32_val (x : U64) (h : x.val < 2 ^ 32) : (UScalar.cast .U32 x).val = x.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)

theorem cast_u64_usize (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
  have := x.hBounds
  rcases System.Platform.numBits_eq with h' | h' <;> simp_all [UScalarTy.numBits] <;> omega

set_option maxHeartbeats 4000000 in
open Refines.JamPvm in
/-- **Standard program initialisation** $Y$ (GP v0.8.1 §A.7): `standard_init b a` returns jam-lean's
    `standardInit` of the octets, read through `byteArray`, `regsOf` and `memoryOf`, and its RAM satisfies
    `MemInv` (so the memory theorems apply to it). No hypotheses. -/
theorem standard_init_spec (b a : Slice U8) :
    standard_init b a ⦃ r =>
      r.map (fun t => (byteArray (alloc.vec.Vec.deref t.1), regsOf t.2.1, memoryOf t.2.2)) =
        PVM.standardInit (byteArray b) (byteArray a) ∧ ∀ t ∈ r, MemInv t.2.2 ⦄ := by
  unfold standard_init
  rw [Spec.Pvm.standardInit_eq, Spec.Pvm.validJamBlob?_eq]
  have hU := usize_ge
  step as ⟨i1, hi1⟩
  have hi1v : i1.val = a.val.length := by rw [hi1, cast_u64_usize]; rfl
  by_cases ha : i1 > INPUT_SIZE
  · simp only [ha, ite_true, WP.spec_ok, Option.map_none]
    rw [if_pos (show (byteArray a).size > PVM.inputSize by
      rw [byteArray_size, Spec.Pvm.inputSize_eq]; simp [INPUT_SIZE] at ha; simp [Slice.length]; omega)]
    simp
  · simp only [ha, ite_false]
    have haL : a.val.length ≤ 2 ^ 24 := by simp [INPUT_SIZE] at ha; omega
    rw [if_neg (show ¬ (byteArray a).size > PVM.inputSize by
      rw [byteArray_size, Spec.Pvm.inputSize_eq]; simp [Slice.length]; omega)]
    step with parse_std_spec b as ⟨o, ho⟩
    rcases o with _ | jb
    · simp only [Option.map_none] at ho
      rw [← ho]; simp
    · simp only [Option.map_some] at ho
      rw [← ho, Option.bind_some]
      obtain ⟨hb1, hb2, hb3, hb4⟩ := Spec.Pvm.parseStd?_bounds ho.symm
      have hfit := Spec.Pvm.standardInit_fit_never_fails ho.symm
      obtain ⟨hs1, hs2, hs3, hs4⟩ := jamBlobOf_sizes jb
      rw [if_neg hfit, Option.map_some]
      rw [hs1] at hb1; rw [hs2] at hb2; rw [hs3] at hb3; rw [hs4] at hb4
      dsimp only
      step as ⟨ro, hro⟩
      have hrov : ro.val = jb.ro.length := by rw [hro, cast_u64_usize]; rfl
      step as ⟨rw, hrw⟩
      have hrwv : rw.val = jb.rw.length := by rw [hrw, cast_u64_usize]; rfl
      step as ⟨z, hz⟩
      have hzv : z.val = jb.heap_pages.val := by
        rw [hz, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
      step as ⟨s, hs⟩
      have hsv : s.val = jb.stack_size.val := by
        rw [hs, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
      simp only [ZONE_SIZE, INPUT_SIZE, TWO32]
      step as ⟨i4, hi4⟩
      step with round_zone_spec ro (by omega) as ⟨i5, hi5⟩
      have hz5 := roundZone_le ro.val
      step as ⟨i6, hi6⟩
      step as ⟨i7, hi7⟩
      step as ⟨i8, hi8⟩
      step with round_zone_spec i8 (by scalar_tac) as ⟨i9, hi9⟩
      have hz9 := roundZone_le i8.val
      step as ⟨i10, hi10⟩
      step with round_zone_spec s (by omega) as ⟨i11, hi11⟩
      have hz11 := roundZone_le s.val
      step as ⟨i12, hi12⟩
      step as ⟨i13, hi13⟩
      rw [hs1, hs2, hs3, hs4] at hfit
      simp only [Spec.Pvm.zoneSize_eq, Spec.Pvm.inputSize_eq, Spec.Pvm.pageSize_eq] at hfit
      have hf : ¬ i13 > 4294967296#u64 := by
        rw [hi8, hrwv, hi7, hzv] at hi9
        rw [hrov] at hi5
        rw [hsv] at hi11
        have : i13.val ≤ 2 ^ 32 := by
          have e : jb.rw.length + jb.heap_pages.val * 2 ^ 12 = jb.rw.length + jb.heap_pages.val * 4096 := by norm_num
          rw [e] at hfit
          scalar_tac
        scalar_tac
      simp only [hf, ite_false]
      have hi5' : i5.val = PVM.roundZone jb.ro.length := by rw [hi5, hrov]
      have hi9' : i9.val = PVM.roundZone (jb.rw.length + jb.heap_pages.val * 4096) := by
        rw [hi9, hi8, hrwv, hi7, hzv]
      have hi11' : i11.val = PVM.roundZone jb.stack_size.val := by rw [hi11, hsv]
      have hZro := roundZone_le jb.ro.length
      step as ⟨i14, hi14⟩
      step as ⟨rw_start, hrs⟩
      step as ⟨i15, hi15⟩
      step as ⟨stack_end, hse⟩
      step as ⟨i16, hi16⟩
      step as ⟨arg_start, has⟩
      have hsev : stack_end.val = PVM.stackEnd := by rw [Spec.Pvm.stackEnd_eq]; scalar_tac
      have hasv : arg_start.val = PVM.argStart := by rw [Spec.Pvm.argStart_eq]; scalar_tac
      have hrsv : rw_start.val = 2 * 2 ^ 16 + PVM.roundZone jb.ro.length := by scalar_tac
      step with empty_spec as ⟨m, hmi, hm⟩
      step as ⟨i17, hi17⟩
      step as ⟨i18, hi18⟩
      have hi18v : i18.val = 16 := by rw [hi18, cast_u32_val _ (by scalar_tac)]; scalar_tac
      step with round_page_spec ro (by omega) as ⟨i19, hi19⟩
      have hPro := roundPage_le jb.ro.length
      step as ⟨i20, hi20⟩
      step as ⟨i21, hi21⟩
      have hi21v : i21.val = PVM.roundPage jb.ro.length / 4096 := by
        rw [hi21, cast_u32_val _ (by rw [hi20, hi19, hrov]; omega), hi20, hi19, hrov]
      step with set_pages_spec m i18 i21 memory.Perm.Read hmi (by rw [hi18v, hi21v]; omega)
        as ⟨m1, hm1i, hm1⟩
      step as ⟨i22, hi22⟩
      step as ⟨i23, hi23⟩
      have hi23v : i23.val = (2 * 2 ^ 16 + PVM.roundZone jb.ro.length) / 4096 := by
        rw [hi23, cast_u32_val _ (by rw [hi22, hrsv]; omega), hi22, hrsv]
      step with round_page_spec rw (by omega) as ⟨i24, hi24⟩
      have hPrw := roundPage_le jb.rw.length
      step as ⟨i25, hi25⟩
      step as ⟨i26, hi26⟩
      step as ⟨i27, hi27⟩
      have hi27v : i27.val = PVM.roundPage jb.rw.length / 4096 + jb.heap_pages.val := by
        rw [hi27, cast_u32_val _ (by rw [hi26, hi25, hi24, hrwv, hzv]; omega), hi26, hi25, hi24, hrwv, hzv]
      step with set_pages_spec m1 i23 i27 memory.Perm.Write hm1i (by rw [hi23v, hi27v]; omega)
        as ⟨m2, hm2i, hm2⟩
      step with round_page_spec s (by omega) as ⟨i28, hi28⟩
      have hPs := roundPage_le jb.stack_size.val
      have hi28v : i28.val = PVM.roundPage jb.stack_size.val := by rw [hi28, hsv]
      step as ⟨i29, hi29⟩
      step as ⟨i30, hi30⟩
      step as ⟨i31, hi31⟩
      have hSE : PVM.stackEnd = 4278059008 := by rw [Spec.Pvm.stackEnd_eq]; norm_num
      have hAS : PVM.argStart = 4278124544 := by rw [Spec.Pvm.argStart_eq]; norm_num
      have hi31v : i31.val = (PVM.stackEnd - PVM.roundPage jb.stack_size.val) / 4096 := by
        rw [hi31, cast_u32_val _ (by rw [hi30, hi29, hsev, hi28v]; omega), hi30, hi29, hsev, hi28v]
      step as ⟨i32, hi32⟩
      step as ⟨i33, hi33⟩
      have hi33v : i33.val = PVM.roundPage jb.stack_size.val / 4096 := by
        rw [hi33, cast_u32_val _ (by rw [hi32, hi28v]; omega), hi32, hi28v]
      step with set_pages_spec m2 i31 i33 memory.Perm.Write hm2i (by rw [hi31v, hi33v]; omega)
        as ⟨m3, hm3i, hm3⟩
      step as ⟨i34, hi34⟩
      step as ⟨i35, hi35⟩
      have hi35v : i35.val = PVM.argStart / 4096 := by
        rw [hi35, cast_u32_val _ (by rw [hi34, hasv]; omega), hi34, hasv]
      step as ⟨i37, hi37⟩
      have hi37v : i37.val = a.val.length := by rw [hi37, cast_u64_usize]; rfl
      step with round_page_spec i37 (by omega) as ⟨i38, hi38⟩
      have hPa := roundPage_le a.val.length
      step as ⟨i39, hi39⟩
      step as ⟨i40, hi40⟩
      have hi40v : i40.val = PVM.roundPage a.val.length / 4096 := by
        rw [hi40, cast_u32_val _ (by rw [hi39, hi38, hi37v]; omega), hi39, hi38, hi37v]
      step with set_pages_spec m3 i35 i40 memory.Perm.Read hm3i (by rw [hi35v, hi40v]; omega)
        as ⟨m4, hm4i, hm4⟩
      step as ⟨i41, hi41⟩
      have hi41v : i41.val = 2 ^ 16 := by rw [hi41, cast_u32_val _ (by simp)]; simp
      step with write_bytes_spec m4 i41 (alloc.vec.Vec.deref jb.ro) hm4i as ⟨m5, hm5i, hm5⟩
      step as ⟨i42, hi42⟩
      have hi42v : i42.val = 2 * 2 ^ 16 + PVM.roundZone jb.ro.length := by
        rw [hi42, cast_u32_val _ (by rw [hrsv]; omega), hrsv]
      step with write_bytes_spec m5 i42 (alloc.vec.Vec.deref jb.rw) hm5i as ⟨m6, hm6i, hm6⟩
      step as ⟨i43, hi43⟩
      have hi43v : i43.val = PVM.argStart := by
        rw [hi43, cast_u32_val _ (by rw [hasv]; omega), hasv]
      step with write_bytes_spec m6 i43 a hm6i as ⟨m7, hm7i, hm7⟩
      step as ⟨i44, hi44⟩
      step as ⟨regs1, hr1⟩
      step as ⟨regs2, hr2⟩
      step as ⟨regs3, hr3⟩
      step as ⟨i46, hi46⟩
      step as ⟨regs4, hr4⟩
      simp only [WP.spec_ok, Option.map_some, Option.mem_def, Option.some.injEq, forall_eq']
      refine ⟨?_, hm7i⟩
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · show regsOf regs4 = PVM.initialRegs (byteArray a)
        rw [← Vector.toList_inj, Spec.Pvm.initialRegs_toList]
        simp only [regsOf, hr4, hr3, hr2, hr1, Std.Array.set, Std.Array.repeat]
        have hi44v : i44.val = 2 ^ 32 - 2 ^ 16 := by scalar_tac
        have hi46v : i46.val = (byteArray a).size := by rw [hi46, cast_u64_usize, byteArray_size]; rfl
        simp [hi44v, hi46v, hsev, hasv]
        done
      · show memoryOf m7 = PVM.initialMemory (jamBlobOf jb) (byteArray a)
        rw [Spec.Pvm.initialMemory_eq, hm7, hm6, hm5, hm4, hm3, hm2, hm1, hm, hi18v, hi21v, hi23v, hi27v,
          hi31v, hi33v, hi35v, hi40v, hi41v, hi42v, hi43v, hs1, hs2, hs3, hs4, byteArray_size,
          byteArray_toList]
        simp only [permOf, show (jamBlobOf jb).ro = byteArray (alloc.vec.Vec.deref jb.ro) from rfl,
          show (jamBlobOf jb).rw = byteArray (alloc.vec.Vec.deref jb.rw) from rfl, byteArray_toList,
          show a.length = a.val.length from rfl]



end Refines.JamPvmInit
