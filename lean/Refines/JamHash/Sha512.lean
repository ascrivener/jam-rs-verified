import Refines.JamHash.Keccak
import Spec.Sha512
import Bridge.Sha512

/-! # SHA-512: the Rust `jam_hash::sha512` equals jam-lean's `JAM.Sha512.hash`

`sha512_spec`: for every input slice, the Rust `sha512` returns, without panicking, the 64 octets
of `JAM.Sha512.hash`. `sha512_sha512Refines` restates it as `Bridge.Sha512Refines` of the `Sha512Impl` instance,
the witness that discharges that hypothesis by theorem.

The Rust compresses the message's full blocks in place and pads only the tail, in a fixed 256-octet
buffer (`tail`), so nothing overflows and the theorem holds for every slice: jam-lean's padded
message (`Spec.Sha512.padded`) is never built. The proof relates each block the Rust compresses to
the same block of jam-lean's padded message (`BlockAt`): full blocks (`full_block_spec`, through
`pm_get`) and the tail (`tail_spec`, through `Spec.Sha512.padded_getD` and the length-field lemmas
`lenByte_hi`, `lenByte_lo`). jam-lean is used only through `Spec.Sha512`. -/

open Aeneas Aeneas.Std Result jam_hash Bridge Refines.JamHash.Blake2b Refines.JamHash.Keccak

namespace Refines.JamHash.Sha512

@[step]
theorem rotr_spec (x : U64) (n : U32) (hn : 0 < n.val ∧ n.val < 64) :
    sha512.rotr x n ⦃ y => toU y = JAM.Sha512.rotr (toU x) (UInt64.ofNat n.val) ⦄ := by
  unfold sha512.rotr
  step*
  apply UInt64.toBitVec_inj.mp
  have h1 : (UInt64.ofNat n.val).toBitVec.toNat % 64 = n.val := by simp; omega
  have h2 : (64 - UInt64.ofNat n.val).toBitVec.toNat % 64 = i1.val := by simp; omega
  simp only [toU, JAM.Sha512.rotr, UInt64.toBitVec_or, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft,
    UInt64.toBitVec_ofBitVec, BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', BitVec.toNat_umod]
  rw [show (64 : BitVec 64).toNat = 64 from rfl, h2, h1, ← i_post1, ← i2_post1]
  rfl

/-- The block's octets are the padded message's from `off`, as jam-lean reads them. -/
def BlockAt (block : Std.Array U8 128#usize) (mb : ByteArray) (off : Nat) : Prop :=
  ∀ j (h : j < 128), mb[off + j]! = UInt8.ofNat (block.val[j]'(by simpa using h)).val

@[step]
theorem word_spec (block : Std.Array U8 128#usize) (t : Usize) (ht : t.val < 16) (mb : ByteArray) (off : Nat)
    (hb : BlockAt block mb off) :
    sha512.word block t ⦃ w => toU w = Spec.Sha512.wordAt mb off t.val ⦄ := by
  unfold sha512.word
  have hc : ∀ (x : U8) (i1 : Usize) (n : Nat) (hn : i1.val = n) (hn' : n < 128)
      (hx : x = block.val[i1.val]'(by simp; omega)), toU (UScalar.cast .U64 x) = (mb[off + n]!).toUInt64 := by
    intro x i1 n hn hn' hx
    rw [toU_cast, hb n hn', hx]; simp [hn]
  step*
  simp only [Spec.Sha512.wordAt, show List.range' 0 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.foldl_cons,
    List.foldl_nil]
  rw [toU_or, toU_of_shl8 i25_post1, toU_of_or x6_post1, toU_of_shl8 i21_post1, toU_of_or x5_post1,
    toU_of_shl8 i17_post1, toU_of_or x4_post1, toU_of_shl8 i13_post1, toU_of_or x3_post1,
    toU_of_shl8 i9_post1, toU_of_or x2_post1, toU_of_shl8 i5_post1, toU_of_or x1_post1,
    toU_of_shl8 i1_post1, x_post, i4_post, i8_post, i12_post, i16_post, i20_post, i24_post, i28_post,
    hc i o (8 * t.val + 0) (by omega) (by omega) i_post,
    hc i3 i2 (8 * t.val + 1) (by omega) (by omega) i3_post,
    hc i7 i6 (8 * t.val + 2) (by omega) (by omega) i7_post,
    hc i11 i10 (8 * t.val + 3) (by omega) (by omega) i11_post,
    hc i15 i14 (8 * t.val + 4) (by omega) (by omega) i15_post,
    hc i19 i18 (8 * t.val + 5) (by omega) (by omega) i19_post,
    hc i23 i22 (8 * t.val + 6) (by omega) (by omega) i23_post,
    hc i27 i26 (8 * t.val + 7) (by omega) (by omega) i27_post]
  simp only [Nat.add_assoc, Nat.add_zero]
  rw [UInt64.zero_shiftLeft, UInt64.zero_or]

theorem schedule_loop0_spec (block : Std.Array U8 128#usize) (mb : ByteArray) (off : Nat)
    (hb : BlockAt block mb off) (w : Std.Array U64 80#usize) (t : Usize) (ht : t.val ≤ 16) :
    sha512.schedule_loop0 block w t ⦃ r => r.2.val = 16 ∧
      vec r.1 = (List.range' t.val (16 - t.val)).foldl
        (fun b x => b.setIfInBounds x (Spec.Sha512.wordAt mb off x)) (vec w) ⦄ := by
  unfold sha512.schedule_loop0
  split
  · step with word_spec block t (by scalar_tac) mb off hb as ⟨i, hi⟩
    step as ⟨a, ha⟩
    step as ⟨t1, ht1⟩
    step with schedule_loop0_spec block mb off hb a t1 (by scalar_tac) as ⟨r, hr1, hr2⟩
    refine ⟨hr1, ?_⟩
    rw [hr2, ha, vec_set_eq _ _ _ (by scalar_tac), show t1.val = t.val + 1 by scalar_tac,
      show 16 - t.val = (16 - (t.val + 1)) + 1 by scalar_tac, List.range'_succ, List.foldl_cons, hi]
  · rw [WP.spec_ok]
    refine ⟨by scalar_tac, ?_⟩
    simp [show 16 - t.val = 0 by scalar_tac]
termination_by 16 - t.val
decreasing_by scalar_decr_tac

theorem toU_of_shr {x z : U64} {n : Nat} (hn : n < 64) (h : z.bv = x.bv >>> n) :
    toU z = toU x >>> (UInt64.ofNat n) := by
  apply UInt64.toBitVec_inj.mp
  simp only [toU, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_shiftRight, h, BitVec.ushiftRight_eq',
    BitVec.toNat_umod]
  congr 1
  simp; omega

/-- The schedule step for word `x ≥ 16`. -/
abbrev schedStep (b : Vector UInt64 80) (x : Nat) : Vector UInt64 80 :=
  b.setIfInBounds x
    (b[x - 16]! + (JAM.Sha512.rotr b[x - 15]! 1 ^^^ JAM.Sha512.rotr b[x - 15]! 8 ^^^ b[x - 15]! >>> 7) + b[x - 7]! +
      (JAM.Sha512.rotr b[x - 2]! 19 ^^^ JAM.Sha512.rotr b[x - 2]! 61 ^^^ b[x - 2]! >>> 6))

theorem schedule_loop1_spec (w : Std.Array U64 80#usize) (t : Usize) (ht : 16 ≤ t.val) (ht' : t.val ≤ 80) :
    sha512.schedule_loop1 w t ⦃ w' =>
      vec w' = (List.range' t.val (80 - t.val)).foldl schedStep (vec w) ⦄ := by
  unfold sha512.schedule_loop1
  split
  · step*
    rw [w'_post, a_post, vec_set_eq _ _ _ (by scalar_tac), show t1.val = t.val + 1 by scalar_tac,
      show 80 - t.val = (80 - (t.val + 1)) + 1 by scalar_tac, List.range'_succ, List.foldl_cons]
    congr 1
    have h15 : t.val - 15 < 80 := by omega
    have h2 : t.val - 2 < 80 := by omega
    have h16 : t.val - 16 < 80 := by omega
    have h7 : t.val - 7 < 80 := by omega
    have e15 := toU_at w i i1 (t.val - 15) (by scalar_tac) h15 i1_post
    have e15' := toU_at w i i3 (t.val - 15) (by scalar_tac) h15 i3_post
    have e15'' := toU_at w i i6 (t.val - 15) (by scalar_tac) h15 i6_post
    have e2 := toU_at w i8 i9 (t.val - 2) (by scalar_tac) h2 i9_post
    have e2' := toU_at w i8 i11 (t.val - 2) (by scalar_tac) h2 i11_post
    have e2'' := toU_at w i8 i14 (t.val - 2) (by scalar_tac) h2 i14_post
    have e16 := toU_at w i16 i17 (t.val - 16) (by scalar_tac) h16 i17_post
    have e7 := toU_at w i19 i20 (t.val - 7) (by scalar_tac) h7 i20_post
    simp only [schedStep, ← Spec.Sha512.vget (vec w) _ h15, ← Spec.Sha512.vget (vec w) _ h2,
      ← Spec.Sha512.vget (vec w) _ h16, ← Spec.Sha512.vget (vec w) _ h7]
    rw [i22_post, toU_wrapping_add, i21_post, toU_wrapping_add, i18_post, toU_wrapping_add,
      toU_of_xor s1_post1, toU_of_xor i13_post1, toU_of_shr (by decide) i15_post1, i10_post, i12_post,
      toU_of_xor s0_post1, toU_of_xor i5_post1, toU_of_shr (by decide) i7_post1, i2_post, i4_post,
      e15, e15', e15'', e2, e2', e2'', e16, e7]
    rfl
  · rw [WP.spec_ok]
    simp [show 80 - t.val = 0 by scalar_tac]
termination_by 80 - t.val
decreasing_by scalar_decr_tac

@[step]
theorem schedule_spec (block : Std.Array U8 128#usize) (mb : ByteArray) (off : Nat) (hb : BlockAt block mb off) :
    sha512.schedule block ⦃ w => vec w = Spec.Sha512.sched mb off ⦄ := by
  unfold sha512.schedule
  step with schedule_loop0_spec block mb off hb _ 0#usize (by simp) as ⟨w1, t, ht, hw1⟩
  step with schedule_loop1_spec w1 t (by omega) (by omega) as ⟨w, hw⟩
  rw [hw, hw1, ht, vec_repeat]
  rfl

/-- The working variables of a Rust state array, as jam-lean's tuple. -/
def tup (s : Std.Array U64 8#usize) : Spec.Sha512.S8 :=
  ((vec s)[0], (vec s)[1], (vec s)[2], (vec s)[3], (vec s)[4], (vec s)[5], (vec s)[6], (vec s)[7])

theorem tup_make (x0 x1 x2 x3 x4 x5 x6 x7 : U64) (h) :
    tup (Std.Array.make 8#usize [x0, x1, x2, x3, x4, x5, x6, x7] h) =
      (toU x0, toU x1, toU x2, toU x3, toU x4, toU x5, toU x6, toU x7) := rfl

set_option maxHeartbeats 2000000 in
@[step]
theorem round_spec (s : Std.Array U64 8#usize) (k w : U64) (W : Vector UInt64 80) (x : Nat)
    (hk : toU k = JAM.Sha512.K[x]!) (hw : toU w = W[x]!) :
    sha512.round s k w ⦃ s' => tup s' = Spec.Sha512.roundT W (tup s) x ⦄ := by
  unfold sha512.round
  step*
  have hs : ∀ k (hk : k < 8), toU (s.val[k]'(by simp; omega)) = (vec s)[k] := fun k hk => by simp [vec]
  have ha : toU a = (vec s)[0] := by rw [a_post]; exact hs 0 (by decide)
  have he : toU e = (vec s)[4] := by rw [e_post]; exact hs 4 (by decide)
  have h4 : toU i4 = (vec s)[5] := by rw [i4_post]; exact hs 5 (by decide)
  have h7 : toU i7 = (vec s)[6] := by rw [i7_post]; exact hs 6 (by decide)
  have h9 : toU i9 = (vec s)[7] := by rw [i9_post]; exact hs 7 (by decide)
  have h17 : toU i17 = (vec s)[1] := by rw [i17_post]; exact hs 1 (by decide)
  have h19 : toU i19 = (vec s)[2] := by rw [i19_post]; exact hs 2 (by decide)
  have h24 : toU i24 = (vec s)[3] := by rw [i24_post]; exact hs 3 (by decide)
  have ht1 : toU t1 = (vec s)[7] + (JAM.Sha512.rotr (vec s)[4] 14 ^^^ JAM.Sha512.rotr (vec s)[4] 18 ^^^
      JAM.Sha512.rotr (vec s)[4] 41) + ((vec s)[4] &&& (vec s)[5] ^^^ ~~~(vec s)[4] &&& (vec s)[6]) +
      JAM.Sha512.K[x]! + W[x]! := by
    rw [t1_post, toU_wrapping_add, i12_post, toU_wrapping_add, i11_post, toU_wrapping_add, i10_post,
      toU_wrapping_add, hk, hw, h9, toU_of_xor big_s1_post1, toU_of_xor i2_post1, i_post, i1_post, i3_post, he,
      toU_of_xor ch_post1, toU_of_and i5_post1, toU_of_and i8_post1, i6_post, toU_not, he, h4, h7]
    rfl
  have ht2 : toU t2 = (JAM.Sha512.rotr (vec s)[0] 28 ^^^ JAM.Sha512.rotr (vec s)[0] 34 ^^^
      JAM.Sha512.rotr (vec s)[0] 39) + ((vec s)[0] &&& (vec s)[1] ^^^ (vec s)[0] &&& (vec s)[2] ^^^
      (vec s)[1] &&& (vec s)[2]) := by
    rw [t2_post, toU_wrapping_add, toU_of_xor big_s0_post1, toU_of_xor i15_post1, i13_post, i14_post, i16_post,
      ha, toU_of_xor maj_post1, toU_of_xor i21_post1, toU_of_and i18_post1, toU_of_and i20_post1,
      toU_of_and i22_post1, ha, h17, h19]
    rfl
  rw [tup_make]
  simp only [tup, Spec.Sha512.roundT]
  rw [i23_post, toU_wrapping_add, i25_post, toU_wrapping_add, ht1, ht2, ha, he, h4, h7, h17, h19, h24]

theorem K_spec (k : Nat) (hk : k < 80) :
    toU (sha512.K.val[k]'(by simp; omega)) = JAM.Sha512.K[k]! := by
  rw [Spec.Sha512.K_eq]
  unfold sha512.K
  interval_cases k <;> rfl

theorem compress_loop_spec (w : Std.Array U64 80#usize) (s : Std.Array U64 8#usize) (t : Usize)
    (ht : t.val ≤ 80) :
    sha512.compress_loop w s t ⦃ s' =>
      tup s' = (List.range' t.val (80 - t.val)).foldl (fun b x => Spec.Sha512.roundT (vec w) b x) (tup s) ⦄ := by
  unfold sha512.compress_loop
  split
  · step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    have h80 : t.val < 80 := by scalar_tac
    step with round_spec s i i1 (vec w) t.val (by rw [hi]; exact K_spec _ h80)
      (by rw [toU_at w t i1 t.val rfl h80 hi1, Spec.Sha512.vget (vec w) _ h80]) as ⟨s1, hs1⟩
    step as ⟨t1, ht1⟩
    step with compress_loop_spec w s1 t1 (by scalar_tac) as ⟨s', hs'⟩
    rw [hs', hs1, show t1.val = t.val + 1 by scalar_tac,
      show 80 - t.val = (80 - (t.val + 1)) + 1 by scalar_tac, List.range'_succ, List.foldl_cons]
  · rw [WP.spec_ok]
    simp [show 80 - t.val = 0 by scalar_tac]
termination_by 80 - t.val
decreasing_by scalar_decr_tac

theorem tup_def (s : Std.Array U64 8#usize) :
    tup s = ((vec s)[0], (vec s)[1], (vec s)[2], (vec s)[3], (vec s)[4], (vec s)[5], (vec s)[6], (vec s)[7]) := rfl

theorem vec_make8 (x0 x1 x2 x3 x4 x5 x6 x7 : U64) (h) :
    vec (Std.Array.make 8#usize [x0, x1, x2, x3, x4, x5, x6, x7] h) =
      #v[toU x0, toU x1, toU x2, toU x3, toU x4, toU x5, toU x6, toU x7] := rfl

set_option maxHeartbeats 2000000 in
@[step]
theorem compress_spec (h : Std.Array U64 8#usize) (block : Std.Array U8 128#usize) (mb : ByteArray) (off : Nat)
    (hb : BlockAt block mb off) :
    sha512.compress h block ⦃ h' => vec h' = Spec.Sha512.compressB (vec h) mb off ⦄ := by
  unfold sha512.compress
  step with schedule_spec block mb off hb as ⟨w, hw⟩
  step with compress_loop_spec w h 0#usize (by simp) as ⟨s, hs⟩
  step*
  have hS : (List.range' 0 80).foldl (fun b x => Spec.Sha512.roundT (Spec.Sha512.sched mb off) b x)
      ((vec h)[0], (vec h)[1], (vec h)[2], (vec h)[3], (vec h)[4], (vec h)[5], (vec h)[6], (vec h)[7]) =
      tup s := by
    rw [hs, ← hw, tup_def h, Nat.sub_zero]
  have hh : ∀ k (hk : k < 8), toU (h.val[k]'(by simp; omega)) = (vec h)[k] := fun k hk => by simp [vec]
  have hs' : ∀ k (hk : k < 8), toU (s.val[k]'(by simp; omega)) = (vec s)[k] := fun k hk => by simp [vec]
  have e0 : toU i2 = (vec h)[0] + (vec s)[0] := by
    rw [i2_post, toU_wrapping_add, i_post, i1_post, hh 0 (by decide), hs' 0 (by decide)]
  have e1 : toU i5 = (vec h)[1] + (vec s)[1] := by
    rw [i5_post, toU_wrapping_add, i3_post, i4_post, hh 1 (by decide), hs' 1 (by decide)]
  have e2 : toU i8 = (vec h)[2] + (vec s)[2] := by
    rw [i8_post, toU_wrapping_add, i6_post, i7_post, hh 2 (by decide), hs' 2 (by decide)]
  have e3 : toU i11 = (vec h)[3] + (vec s)[3] := by
    rw [i11_post, toU_wrapping_add, i9_post, i10_post, hh 3 (by decide), hs' 3 (by decide)]
  have e4 : toU i14 = (vec h)[4] + (vec s)[4] := by
    rw [i14_post, toU_wrapping_add, i12_post, i13_post, hh 4 (by decide), hs' 4 (by decide)]
  have e5 : toU i17 = (vec h)[5] + (vec s)[5] := by
    rw [i17_post, toU_wrapping_add, i15_post, i16_post, hh 5 (by decide), hs' 5 (by decide)]
  have e6 : toU i20 = (vec h)[6] + (vec s)[6] := by
    rw [i20_post, toU_wrapping_add, i18_post, i19_post, hh 6 (by decide), hs' 6 (by decide)]
  have e7 : toU i23 = (vec h)[7] + (vec s)[7] := by
    rw [i23_post, toU_wrapping_add, i21_post, i22_post, hh 7 (by decide), hs' 7 (by decide)]
  simp only [Spec.Sha512.compressB, hS, tup_def, ← Spec.Sha512.vget (vec h) 0 (by decide), ← Spec.Sha512.vget (vec h) 1 (by decide), ← Spec.Sha512.vget (vec h) 2 (by decide), ← Spec.Sha512.vget (vec h) 3 (by decide), ← Spec.Sha512.vget (vec h) 4 (by decide), ← Spec.Sha512.vget (vec h) 5 (by decide), ← Spec.Sha512.vget (vec h) 6 (by decide), ← Spec.Sha512.vget (vec h) 7 (by decide)]
  apply vec_ext
  intro j hj
  have hj8 : j < 8 := by simpa using hj
  rcases j with _|_|_|_|_|_|_|_|j
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4
  · exact e5
  · exact e6
  · exact e7
  · omega

theorem mb_get (l : List UInt8) (i : Nat) : (ByteArray.mk l.toArray)[i]! = l.getD i 0 := by
  rw [getElem!_def, Spec.getElem?_ofList, List.getD_eq_getElem?_getD]
  cases l[i]? <;> rfl

/-- jam-lean's padded message of the slice, as a `ByteArray`. -/
abbrev PM (msg : Slice U8) : ByteArray := ⟨(Spec.Sha512.padded (sbytes msg)).toArray⟩

theorem pm_get (msg : Slice U8) (i : Nat) (hi : i < msg.length) :
    (PM msg)[i]! = UInt8.ofNat (msg.val.getD i 0#u8).val := by
  rw [mb_get, Spec.Sha512.padded_getD, if_pos (by simpa using hi), sbytes, getD_mOctets]

theorem full_block_loop_spec (msg : Slice U8) (lo : Usize) (b : Std.Array U8 128#usize) (j : Usize)
    (hlo : lo.val + 128 ≤ msg.length) (hj : j.val ≤ 128) :
    sha512.full_block_loop msg lo b j ⦃ b' =>
      ∀ k, k < 128 → b'.val.getD k 0#u8 = if k < j.val then b.val.getD k 0#u8 else msg.val.getD (lo.val + k) 0#u8 ⦄ := by
  unfold sha512.full_block_loop
  split
  · step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨a, ha⟩
    step as ⟨j1, hj1⟩
    step with full_block_loop_spec msg lo a j1 hlo (by scalar_tac) as ⟨b', hb'⟩
    rename_i k hk
    rw [hb' k hk]
    by_cases hkj : k < j.val
    · simp only [show k < j1.val by scalar_tac, hkj, ite_true, ha, Std.Array.set_val_eq]
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by scalar_tac), ← List.getD_eq_getElem?_getD]
    · by_cases hkj' : k = j.val
      · subst hkj'
        simp only [show j.val < j1.val by scalar_tac, hkj, ite_true, ite_false, ha, Std.Array.set_val_eq]
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simp; scalar_tac), Option.getD_some, hi1,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by scalar_tac), Option.getD_some]
        simp only [hi]
      · simp only [show ¬ k < j1.val by scalar_tac, hkj, ite_false]
  · rw [WP.spec_ok]
    intro k hk
    simp [show k < j.val by scalar_tac]
termination_by 128 - j.val
decreasing_by scalar_decr_tac

theorem getElem_eq_getD128 (b : Std.Array U8 128#usize) (k : Nat) (hk : k < 128) :
    b.val[k]'(by simp; omega) = b.val.getD k 0#u8 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some]

@[step]
theorem full_block_spec (msg : Slice U8) (lo : Usize) (hlo : lo.val + 128 ≤ msg.length) :
    sha512.full_block msg lo ⦃ b => BlockAt b (PM msg) lo.val ⦄ := by
  unfold sha512.full_block
  step with full_block_loop_spec msg lo (Std.Array.repeat 128#usize 0#u8) 0#usize hlo (by simp) as ⟨b, hb⟩
  intro j hj
  have := hb j hj
  rw [ite_eq_right (by simp)] at this
  rw [pm_get _ _ (by omega), getElem_eq_getD128 _ _ hj, this]

theorem getD_set256 (b : Std.Array U8 256#usize) (i : Usize) (v : U8) (k : Nat) (hi : i.val < 256) :
    (b.set i v).val.getD k 0#u8 = if i.val = k then v else b.val.getD k 0#u8 := by
  rw [Std.Array.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set]
  split
  · rename_i h; subst h; rw [if_pos (by simp; omega)]; rfl
  · rw [← List.getD_eq_getElem?_getD]

theorem tail_loop0_spec (msg : Slice U8) (lo : Usize) (b : Std.Array U8 256#usize) (rest j : Usize)
    (hrest : lo.val + rest.val = msg.length) (hr : rest.val < 128) (hj : j.val ≤ rest.val) :
    sha512.tail_loop0 msg lo b rest j ⦃ b' =>
      ∀ k, k < 256 → b'.val.getD k 0#u8 =
        if j.val ≤ k ∧ k < rest.val then msg.val.getD (lo.val + k) 0#u8 else b.val.getD k 0#u8 ⦄ := by
  unfold sha512.tail_loop0
  split
  · step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨a, ha⟩
    step as ⟨j1, hj1⟩
    step with tail_loop0_spec msg lo a rest j1 hrest hr (by scalar_tac) as ⟨b', hb'⟩
    rename_i k hk
    rw [hb' k hk, ha, getD_set256 _ _ _ _ (by scalar_tac)]
    by_cases hkj : k = j.val
    · subst hkj
      rw [if_neg (by scalar_tac), if_pos rfl, if_pos (by scalar_tac), hi1,
        List.getD_eq_getElem?_getD (l := msg.val), List.getElem?_eq_getElem (by scalar_tac), Option.getD_some]
      simp only [hi]
    · rw [if_neg (Ne.symm hkj)]
      by_cases h1 : j1.val ≤ k ∧ k < rest.val
      · rw [if_pos h1, if_pos (by scalar_tac)]
      · rw [if_neg h1, if_neg (by scalar_tac)]
  · rw [WP.spec_ok]
    intro k hk
    rw [if_neg (by scalar_tac)]
termination_by rest.val - j.val
decreasing_by scalar_decr_tac

/-- Octet `q < 8` of a 64-bit word, big-endian. -/
abbrev beByte (x : U64) (q : Nat) : UInt8 := UInt8.ofNat (x.val / 2 ^ (8 * (7 - q)))

theorem ofNat_cast_shr (x z : U64) (s : Nat) (hs : s < 64) (h : z.val = x.val >>> s) :
    UInt8.ofNat (UScalar.cast .U8 z).val = UInt8.ofNat (x.val / 2 ^ s) := by
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', UScalar.cast_val_eq, UInt8.toNat_ofNat', h, Nat.shiftRight_eq_div_pow]
  simp [UScalarTy.numBits]

theorem tail_loop1_spec (b : Std.Array U8 256#usize) (e : Usize) (hi lo : U64) (k : Usize)
    (he : 16 ≤ e.val) (he' : e.val ≤ 256) (hk : k.val ≤ 8) :
    sha512.tail_loop1 b e hi lo k ⦃ b' => ∀ i, i < 256 →
      UInt8.ofNat (b'.val.getD i 0#u8).val =
        if e.val - 16 + k.val ≤ i ∧ i < e.val - 8 then beByte hi (i - (e.val - 16))
        else if e.val - 8 + k.val ≤ i ∧ i < e.val then beByte lo (i - (e.val - 8))
        else UInt8.ofNat (b.val.getD i 0#u8).val ⦄ := by
  unfold sha512.tail_loop1
  split
  · step*
    have hq : k.val < 8 := by scalar_tac
    have hi4 : i4.val = e.val - 16 + k.val := by scalar_tac
    have hi9 : i9.val = e.val - 8 + k.val := by scalar_tac
    have hk1 : k1.val = k.val + 1 := by scalar_tac
    have hs1 : i1.val = 8 * (7 - k.val) := by scalar_tac
    have hs6 : i6.val = 8 * (7 - k.val) := by scalar_tac
    have c5 : UInt8.ofNat i5.val = beByte hi k.val := by
      rw [i5_post, ofNat_cast_shr hi i2 i1.val (by omega) i2_post, hs1]
    have c10 : UInt8.ofNat i10.val = beByte lo k.val := by
      rw [i10_post, ofNat_cast_shr lo i7 i6.val (by omega) i7_post, hs6]
    rw [b'_post i i_post, a_post, getD_set256 _ _ _ _ (by omega), b1_post, getD_set256 _ _ _ _ (by omega),
      hi4, hi9, hk1]
    by_cases h9 : e.val - 8 + k.val = i
    · subst h9
      rw [if_neg (by omega), if_neg (by omega), if_pos rfl, c10, if_neg (by omega), if_pos (by omega)]
      congr 2; omega
    · rw [if_neg h9]
      by_cases h4 : e.val - 16 + k.val = i
      · subst h4
        rw [if_neg (by omega), if_neg (by omega), if_pos rfl, c5, if_pos (by omega)]
        congr 2; omega
      · rw [if_neg h4]
        split_ifs <;> first | rfl | omega
  · rw [WP.spec_ok]
    intro i hi'
    rw [if_neg (by scalar_tac), if_neg (by scalar_tac)]
termination_by 8 - k.val
decreasing_by scalar_decr_tac

theorem ofNat_mod256 (x : Nat) : UInt8.ofNat (x % 256) = UInt8.ofNat x := by
  apply UInt8.toNat_inj.mp; simp

@[step]
theorem tail_spec (msg : Slice U8) (lo : Usize) (hlo : lo.val = 128 * (msg.length / 128)) :
    sha512.tail msg lo ⦃ r =>
      r.2.val = (if msg.length % 128 + 17 ≤ 128 then 1 else 2) ∧
      ∀ j, j < 128 * r.2.val → (PM msg)[lo.val + j]! = UInt8.ofNat (r.1.val.getD j 0#u8).val ⦄ := by
  unfold sha512.tail
  simp only
  have hmod := Nat.mod_add_div msg.length 128
  have hml : msg.len.val = msg.length := by simp
  step as ⟨rest, hrest⟩
  have hrest' : rest.val = msg.length % 128 := by rw [hrest, hml, hlo]; omega
  step with tail_loop0_spec msg lo (Std.Array.repeat 256#usize 0#u8) rest 0#usize (by omega)
    (by have := Nat.mod_lt msg.length (show 128 > 0 by decide); omega) (by simp) as ⟨b1, hb1⟩
  step as ⟨a, ha⟩
  step as ⟨i1, hi1⟩
  have hbl : (if i1 ≤ 128#usize then ok 1#usize else ok 2#usize) ⦃ b =>
      b.val = (if msg.length % 128 + 17 ≤ 128 then 1 else 2) ∧ (b.val = 1 ∨ b.val = 2) ⦄ := by
    split
    · rename_i hc; rw [WP.spec_ok]; rw [if_pos (by scalar_tac)]; simp
    · rename_i hc; rw [WP.spec_ok]; rw [if_neg (by scalar_tac)]; simp
  step with hbl as ⟨blocks, hblocks, hb12⟩
  have hmax : (128#usize).val * blocks.val ≤ Usize.max := by
    rcases hb12 with h | h <;> rw [h] <;> scalar_tac
  step as ⟨e, he⟩
  step*
  step with tail_loop1_spec a e hi lo_bits 0#usize (by rcases hb12 with h | h <;> scalar_tac)
    (by rcases hb12 with h | h <;> scalar_tac) (by simp) as ⟨b2, hb2⟩
  refine ⟨hblocks, ?_⟩
  intro j hj
  have hn : (sbytes msg).length = msg.length := by simp
  have hr128 : rest.val < 128 := by have := Nat.mod_lt msg.length (show 128 > 0 by decide); omega
  have hre : rest.val + 17 ≤ e.val := by rw [he, hblocks, hrest']; split <;> omega
  have he256 : e.val ≤ 256 := by rcases hb12 with h | h <;> omega
  have hPl : (Spec.Sha512.padded (sbytes msg)).length = lo.val + e.val := by
    rw [Spec.Sha512.padded_length, hn, he, hblocks, hlo, Nat.mul_add]
  have hlenv : len.val = msg.length := by rw [len_post, cast_u64_val, hml]
  have hhiv : hi.val = msg.length / 2 ^ 61 := by rw [hi_post, hlenv, Nat.shiftRight_eq_div_pow]
  have hlov : lo_bits.val = (8 * msg.length) % 2 ^ 64 := by
    rw [lo_bits_post, hlenv, Nat.shiftLeft_eq]; simp [U64.size, U64.numBits]; ring_nf
  have hj256 : j < 256 := by omega
  have hadef : ∀ k, k < 256 → a.val.getD k 0#u8 =
      if rest.val = k then 128#u8 else if k < rest.val then msg.val.getD (lo.val + k) 0#u8 else 0#u8 := by
    intro k hk
    rw [ha, getD_set256 _ _ _ _ (by omega), hb1 k hk]
    by_cases h1 : rest.val = k
    · rw [if_pos h1, if_pos h1]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : k < rest.val
      · rw [if_pos ⟨Nat.zero_le _, h2⟩, if_pos h2]
      · rw [if_neg (by omega), if_neg h2, getD_repeat]
  rw [hb2 j hj256, mb_get, Spec.Sha512.padded_getD, hn, hPl]
  by_cases hA : j < rest.val
  · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), hadef j hj256, if_neg (by omega), if_pos hA,
      sbytes, getD_mOctets]
  · rw [if_neg (by omega)]
    by_cases hB : j = rest.val
    · subst hB
      rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), hadef _ hj256, if_pos rfl]; rfl
    · rw [if_neg (by omega)]
      by_cases hC : lo.val + j < lo.val + e.val - 16
      · rw [if_pos hC, if_neg (by omega), if_neg (by omega), hadef j hj256, if_neg (by omega), if_neg (by omega)]
        rfl
      · rw [if_neg hC, if_pos (by omega)]
        by_cases hD : j < e.val - 8
        · rw [if_pos (by omega), beByte, hhiv, ← ofNat_mod256,
            show lo.val + j - (lo.val + e.val - 16) = j - (e.val - 16) by omega,
            Spec.Sha512.lenByte_hi _ _ (by omega), Nat.mod_mod]
          exact ofNat_mod256 _
        · rw [if_neg (by omega), if_pos (by omega), beByte, hlov, ← ofNat_mod256,
            show lo.val + j - (lo.val + e.val - 16) = j - (e.val - 16) by omega,
            Spec.Sha512.lenByte_lo _ _ (by omega) (by omega),
            show 7 - (j - (e.val - 8)) = 15 - (j - (e.val - 16)) by omega, Nat.mod_mod]
          exact ofNat_mod256 _

theorem tail_block_loop_spec (t : Std.Array U8 256#usize) (i : Usize) (c : Std.Array U8 128#usize) (j : Usize)
    (hi : i.val < 2) (hj : j.val ≤ 128) :
    sha512.tail_block_loop t i c j ⦃ c' =>
      ∀ k, k < 128 → c'.val.getD k 0#u8 = if k < j.val then c.val.getD k 0#u8 else t.val.getD (128 * i.val + k) 0#u8 ⦄ := by
  unfold sha512.tail_block_loop
  split
  · step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨a, ha⟩
    step as ⟨j1, hj1⟩
    step with tail_block_loop_spec t i a j1 hi (by scalar_tac) as ⟨c', hc'⟩
    rename_i k hk
    rw [hc' k hk]
    by_cases hkj : k < j.val
    · simp only [show k < j1.val by scalar_tac, hkj, ite_true, ha, Std.Array.set_val_eq]
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by scalar_tac), ← List.getD_eq_getElem?_getD]
    · by_cases hkj' : k = j.val
      · subst hkj'
        simp only [show j.val < j1.val by scalar_tac, hkj, ite_true, ite_false, ha, Std.Array.set_val_eq]
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simp; scalar_tac), Option.getD_some, hi3,
          List.getD_eq_getElem?_getD (l := t.val), List.getElem?_eq_getElem (by scalar_tac), Option.getD_some]
        simp only [hi2, hi1]
      · simp only [show ¬ k < j1.val by scalar_tac, hkj, ite_false]
  · rw [WP.spec_ok]
    intro k hk
    simp [show k < j.val by scalar_tac]
termination_by 128 - j.val
decreasing_by scalar_decr_tac

@[step]
theorem tail_block_spec (msg : Slice U8) (lo : Nat) (t : Std.Array U8 256#usize) (blocks : Nat) (i : Usize)
    (hb : blocks ≤ 2) (hi : i.val < blocks)
    (hT : ∀ j, j < 128 * blocks → (PM msg)[lo + j]! = UInt8.ofNat (t.val.getD j 0#u8).val) :
    sha512.tail_block t i ⦃ c => BlockAt c (PM msg) (lo + 128 * i.val) ⦄ := by
  unfold sha512.tail_block
  step with tail_block_loop_spec t i (Std.Array.repeat 128#usize 0#u8) 0#usize (by omega) (by simp) as ⟨c, hc⟩
  intro j hj
  have := hc j hj
  rw [ite_eq_right (by simp)] at this
  rw [getElem_eq_getD128 _ _ hj, this, Nat.add_assoc, hT _ (by omega)]

theorem sha512_loop0_spec (msg : Slice U8) (full : Usize) (h : Std.Array U64 8#usize) (i : Usize)
    (hfull : 128 * full.val ≤ msg.length) (hi : i.val ≤ full.val) :
    sha512.sha512_loop0 msg full h i ⦃ h' =>
      vec h' = (List.range' i.val (full.val - i.val)).foldl
        (fun h k => Spec.Sha512.compressB h (PM msg) (128 * k)) (vec h) ⦄ := by
  unfold sha512.sha512_loop0
  split
  · step as ⟨i1, hi1⟩
    step with full_block_spec msg i1 (by scalar_tac) as ⟨b, hb⟩
    step with compress_spec h b (PM msg) i1.val hb as ⟨h1, hh1⟩
    step as ⟨i2, hi2⟩
    step with sha512_loop0_spec msg full h1 i2 hfull (by scalar_tac) as ⟨h', hh'⟩
    rw [hh', hh1, show i2.val = i.val + 1 by scalar_tac,
      show full.val - i.val = (full.val - (i.val + 1)) + 1 by scalar_tac, List.range'_succ, List.foldl_cons, hi1]
  · rw [WP.spec_ok]
    simp [show full.val - i.val = 0 by scalar_tac]
termination_by full.val - i.val
decreasing_by scalar_decr_tac

theorem sha512_loop1_spec (msg : Slice U8) (lo : Nat) (h : Std.Array U64 8#usize) (t : Std.Array U8 256#usize)
    (blocks i : Usize) (hb : blocks.val ≤ 2) (hi : i.val ≤ blocks.val)
    (hT : ∀ j, j < 128 * blocks.val → (PM msg)[lo + j]! = UInt8.ofNat (t.val.getD j 0#u8).val) :
    sha512.sha512_loop1 h t blocks i ⦃ h' =>
      vec h' = (List.range' i.val (blocks.val - i.val)).foldl
        (fun h k => Spec.Sha512.compressB h (PM msg) (lo + 128 * k)) (vec h) ⦄ := by
  unfold sha512.sha512_loop1
  split
  · step with tail_block_spec msg lo t blocks.val i hb (by scalar_tac) hT as ⟨c, hc⟩
    step with compress_spec h c (PM msg) _ hc as ⟨h1, hh1⟩
    step as ⟨i1, hi1⟩
    step with sha512_loop1_spec msg lo h1 t blocks i1 hb (by scalar_tac) hT as ⟨h', hh'⟩
    rw [hh', hh1, show i1.val = i.val + 1 by scalar_tac,
      show blocks.val - i.val = (blocks.val - (i.val + 1)) + 1 by scalar_tac, List.range'_succ, List.foldl_cons]
  · rw [WP.spec_ok]
    simp [show blocks.val - i.val = 0 by scalar_tac]
termination_by blocks.val - i.val
decreasing_by scalar_decr_tac

/-- Output octet `k` of jam-lean's SHA-512, from the state `H` (big-endian). -/
abbrev sbyte (H : Vector UInt64 8) (k : Nat) (hk : k < 64) : UInt8 :=
  (H[k / 8]'(by omega) >>> (8 * (7 - k % 8)).toUInt64).toUInt8

theorem sha512_loop2_spec (h : Std.Array U64 8#usize) (out : Std.Array U8 64#usize) (j : Usize)
    (hj : j.val ≤ 64) :
    sha512.sha512_loop2 h out j ⦃ out' => ∀ k (hk : k < 64),
      UInt8.ofNat (out'.val.getD k 0#u8).val =
        if k < j.val then UInt8.ofNat (out.val.getD k 0#u8).val else sbyte (vec h) k hk ⦄ := by
  unfold sha512.sha512_loop2
  split
  · step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5, hi5'⟩
    step as ⟨i6, hi6⟩
    step as ⟨a, ha⟩
    step as ⟨j1, hj1⟩
    step with sha512_loop2_spec h a j1 (by scalar_tac) as ⟨out', hout'⟩
    rename_i k hk
    rw [hout' k hk]
    by_cases hkj : k < j.val
    · simp only [show k < j1.val by scalar_tac, hkj, ite_true, ha, Std.Array.set_val_eq]
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by scalar_tac), ← List.getD_eq_getElem?_getD]
    · by_cases hkj' : k = j.val
      · subst hkj'
        simp only [show j.val < j1.val by scalar_tac, hkj, ite_true, ite_false, ha, Std.Array.set_val_eq]
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simp; scalar_tac), Option.getD_some, hi6,
          byte_eq i5 i1 i4.val (by scalar_tac) hi5']
        simp only [sbyte, hi4, hi3, hi2]
        rw [toU_at h i i1 (j.val / 8) (by scalar_tac) (by simp; omega) hi1]
      · simp only [show ¬ k < j1.val by scalar_tac, hkj, ite_false]
  · rw [WP.spec_ok]
    intro k hk
    simp [show k < j.val by scalar_tac]
termination_by 64 - j.val
decreasing_by scalar_decr_tac

theorem getElem_flatMap8 (l : List UInt64) (f : UInt64 → List UInt8) (hf : ∀ x, (f x).length = 8)
    (k : Nat) (hk : k < (l.flatMap f).length) :
    (l.flatMap f)[k] = (f (l[k / 8]'(by
        rw [Spec.Sha512.flatMap_length_const _ _ 8 hf] at hk; omega)))[k % 8]'(by rw [hf]; omega) := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x t ih =>
    simp only [List.flatMap_cons]
    by_cases h8 : k < 8
    · rw [List.getElem_append_left (by rw [hf]; exact h8)]
      simp [Nat.div_eq_of_lt h8, Nat.mod_eq_of_lt h8]
    · rw [List.getElem_append_right (by rw [hf]; omega)]
      have hk' : k - 8 < (t.flatMap f).length := by
        simp only [List.flatMap_cons, List.length_append, hf] at hk; omega
      rw [ih (k - (f x).length) (by rw [hf]; exact hk')]
      have e1 : (k - (f x).length) / 8 = k / 8 - 1 := by rw [hf]; omega
      have e2 : (k - (f x).length) % 8 = k % 8 := by rw [hf]; omega
      have e3 : k / 8 = (k / 8 - 1) + 1 := by omega
      simp only [e1, e2]
      conv_rhs => rw [List.getElem_cons, dif_neg (by omega)]

set_option maxHeartbeats 2000000 in
/-- **SHA-512**: for every input, the Rust `sha512` returns, without panicking, the 64 octets of
    jam-lean's `JAM.Sha512.hash`. No hypotheses. -/
theorem sha512_spec (msg : Slice U8) :
    sha512.sha512 msg ⦃ b => abytes b = JAM.Sha512.hash (sbytes msg) ⦄ := by
  unfold sha512.sha512
  simp only
  step as ⟨full, hfull⟩
  have hml : msg.len.val = msg.length := by simp
  step with sha512_loop0_spec msg full sha512.H0 0#usize (by scalar_tac) (by simp) as ⟨h, hh⟩
  step as ⟨i1, hi1⟩
  step with tail_spec msg i1 (by rw [hi1, hfull, hml]) as ⟨t, blocks, hblocks, hT⟩
  have hb2 : blocks.val ≤ 2 := by rw [hblocks]; split <;> omega
  step with sha512_loop1_spec msg i1.val h t blocks 0#usize hb2 (by simp) hT as ⟨h1, hh1⟩
  step with sha512_loop2_spec h1 (Std.Array.repeat 64#usize 0#u8) 0#usize (by simp) as ⟨out, hout⟩
  have vH0 : vec sha512.H0 = JAM.Sha512.H0 := by rw [Spec.Sha512.H0_eq]; unfold sha512.H0; rfl
  have hsize : (PM msg).size / 128 = full.val + blocks.val := by
    show (Spec.Sha512.padded (sbytes msg)).toArray.size / 128 = _
    rw [List.size_toArray, Spec.Sha512.padded_length, hblocks, hfull, hml]
    simp
  rw [Nat.sub_zero] at hh hh1
  have hfold : (List.range' 0 ((PM msg).size / 128)).foldl (fun h i => Spec.Sha512.compressB h (PM msg) (128 * i))
      JAM.Sha512.H0 = vec h1 := by
    rw [hsize, ← List.range'_append, List.foldl_append, ← vH0, ← hh, Nat.zero_add, Nat.one_mul, hh1,
      show List.range' full.val blocks.val = (List.range' 0 blocks.val).map (full.val + ·) by
        rw [List.map_add_range']; simp, List.foldl_map]
    refine congrArg (fun f => List.foldl f (vec h) (List.range' 0 blocks.val)) ?_
    funext g k
    rw [hi1, Nat.mul_add]
  rw [Spec.Sha512.hash_eq]
  simp only [show (ByteArray.mk (Spec.Sha512.padded (sbytes msg)).toArray) = PM msg from rfl, hfold]
  apply List.ext_getElem
  · rw [Spec.Sha512.flatMap_length_const _ _ 8 (by intro x; simp)]; simp [abytes]
  · intro k hk1 hk2
    have hk64 : k < 64 := by simpa [abytes] using hk1
    rw [getElem_flatMap8 _ _ (by intro x; simp) k hk2]
    have := hout k hk64
    rw [ite_eq_right (by simp)] at this
    simp only [abytes, List.getElem_map]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some] at this
    rw [this]
    simp [sbyte]

/-- The Rust `Sha512Impl` instance of `jam_hash::Sha512` satisfies `Bridge.Sha512Refines`: the
    witness that discharges that hypothesis by theorem (Ed25519, the Bandersnatch VRFs). -/
theorem sha512_sha512Refines : Sha512Refines sha512.Sha512Impl.Insts.Jam_hashSha512.sha512 :=
  fun m => exists_of_spec (sha512_spec m)

end Refines.JamHash.Sha512

