import Refines.JamBandersnatch.VecBytes

/-! # The VRF transcript (`crates/jam-bandersnatch/src/transcript.rs`)

`squeeze_spec`: the Rust `squeeze` returns jam-lean's `Thin.Transcript.squeeze` of the absorbed
octets, for a SHA-512 instance satisfying `Bridge.Sha512Refines`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamBandersnatch

open jam_crypto_field (Sha512)
open jam_bandersnatch Refines.JamCryptoField Bridge

/-- The Rust octets, as jam-lean's. -/
abbrev toBytes (l : List U8) : List UInt8 := l.map fun b => UInt8.ofNat b.val

theorem suite_id_bytes : toBytes transcript.SUITE_ID.val = JamCrypto.Bandersnatch.Thin.suiteId := by
  rw [Spec.Bandersnatch.suiteId_eq]; unfold transcript.SUITE_ID; simp [Std.Array.make]

theorem suite_id_len : transcript.SUITE_ID.val.length = 27 := by simp

@[simp] theorem deref_val (v : alloc.vec.Vec U8) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

@[simp] theorem to_slice_val {n : Usize} (a : Std.Array U8 n) : (Std.Array.to_slice a).val = a.val := by
  simp [Std.Array.to_slice]

theorem sha512_spec {H : Type} {inst : Sha512 H} (hH : Sha512Refines inst.sha512) (m : Slice U8) :
    inst.sha512 m ⦃ b => toBytes b.val = JAM.Sha512.hash (toBytes m.val) ⦄ := by
  obtain ⟨b, hb, hbv⟩ := hH m
  simp only [hb, WP.spec_ok]; exact hbv

theorem cast_u64_usize (i : Usize) : (UScalar.cast .U64 i).val = i.val := by
  rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
  have := i.hBounds
  rcases System.Platform.numBits_eq with h | h <;>
    simp [UScalarTy.numBits, h] at this ⊢ <;> omega

theorem squeeze_loop0_spec {H : Type} {inst : Sha512 H} (hH : Sha512Refines inst.sha512)
    (seed : Std.Array U8 64#usize) (blocks : Usize) (out : alloc.vec.Vec U8) (i : Usize)
    (hi : i.val ≤ blocks.val) (hlen : out.length + 64 * (blocks.val - i.val) ≤ Usize.max) :
    transcript.squeeze_loop0 inst seed blocks out i ⦃ r =>
      toBytes r.val = toBytes out.val ++ (List.range' i.val (blocks.val - i.val)).flatMap fun k =>
        JAM.Sha512.hash (toBytes seed.val ++ JamCrypto.Modular.natToLE 8 k) ⦄ := by
  unfold transcript.squeeze_loop0
  split
  · have hib : i.val < blocks.val := by scalar_tac
    step as ⟨s, hs⟩
    step with push_all_spec (alloc.vec.Vec.new U8) s (by simp [hs]; scalar_tac) as ⟨mi, hmi⟩
    step as ⟨i1, hi1⟩
    step with push_u64_le_spec mi i1 (by simp [hmi, hs]; scalar_tac) as ⟨mi1, hmi1, hmi1l⟩
    step with sha512_spec hH _ as ⟨h, hh⟩
    step as ⟨s2, hs2⟩
    step with push_all_spec out s2 (by simp [hs2]; scalar_tac) as ⟨out1, hout1⟩
    step as ⟨i2, hi2⟩
    step with squeeze_loop0_spec hH seed blocks out1 i2 (by scalar_tac)
      (by simp [hout1, hs2]; scalar_tac) as ⟨r, hr⟩
    rw [hr, hout1, hs2, hi2]
    have hn : blocks.val - i.val = (blocks.val - (i.val + 1)) + 1 := by omega
    rw [hn, List.range'_succ, List.flatMap_cons]
    simp only [to_slice_val, List.map_append, List.append_assoc]
    congr 2
    rw [deref_val] at hh
    simp only [toBytes] at hh ⊢
    rw [hh, hmi1, hmi, hs, hi1, cast_u64_usize]
    simp
  · have : blocks.val - i.val = 0 := by scalar_tac
    simp [this]
termination_by blocks.val - i.val
decreasing_by scalar_decr_tac

/-- The prefix loop: copies `out[j ..]`, up to index `n`. -/
theorem take_loop_spec (n : Usize) (out res : alloc.vec.Vec U8) (j : Usize)
    (hlen : res.length + (n.val - j.val) ≤ Usize.max) :
    transcript.squeeze_loop1 n out res j ⦃ r =>
      r.val = res.val ++ (out.val.drop j.val).take (n.val - j.val) ⦄ := by
  unfold transcript.squeeze_loop1
  split
  · simp only
    split
    · step as ⟨b, hb⟩
      step as ⟨res1, hres1⟩
      step as ⟨j1, hj1⟩
      step with take_loop_spec n out res1 j1 (by simp [hres1]; scalar_tac) as ⟨r, hr⟩
      rw [hr, hres1, hj1, List.drop_eq_getElem_cons (show j.val < out.val.length by scalar_tac),
        show n.val - j.val = (n.val - (j.val + 1)) + 1 by scalar_tac, List.take_succ_cons]
      simp [hb]
    · simp only [WP.spec_ok]
      rw [List.drop_of_length_le (show out.val.length ≤ j.val by scalar_tac)]; simp
  · simp only [WP.spec_ok]
    rw [show n.val - j.val = 0 by scalar_tac]; simp
termination_by n.val - j.val
decreasing_by scalar_decr_tac

/-- **Squeeze**: the first `n` octets squeezed from a transcript that absorbed `absorbed` are
    jam-lean's `Thin.Transcript.squeeze`. -/
@[step] theorem squeeze_spec {H : Type} {inst : Sha512 H} (hH : Sha512Refines inst.sha512)
    (absorbed : Slice U8) (n : Usize) (ha : absorbed.length + 27 ≤ Usize.max)
    (hn : n.val + 63 + 64 ≤ Usize.max) :
    transcript.squeeze inst absorbed n ⦃ r =>
      toBytes r.val = (JamCrypto.Bandersnatch.Thin.Transcript.squeeze ⟨toBytes absorbed.val⟩ n.val) ∧
      r.length ≤ n.val ⦄ := by
  unfold transcript.squeeze
  step as ⟨s, hs⟩
  step with push_all_spec (alloc.vec.Vec.new U8) s (by simp [hs]; scalar_tac) as ⟨m, hm⟩
  step with push_all_spec m absorbed (by simp [hm, hs]; scalar_tac) as ⟨m1, hm1⟩
  step with sha512_spec hH _ as ⟨seed, hseed⟩
  step as ⟨i, hi⟩
  step as ⟨blocks, hblocks⟩
  have hb64 : 64 * blocks.val ≤ n.val + 63 := by rw [hblocks, hi]; omega
  step with squeeze_loop0_spec hH seed blocks (alloc.vec.Vec.new U8) 0#usize (by simp)
    (by simp; scalar_tac) as ⟨out, hout⟩
  step with take_loop_spec n out (alloc.vec.Vec.new U8) 0#usize (by simp; scalar_tac) as ⟨r, hr⟩
  have hnew : (alloc.vec.Vec.new U8).val = [] := by simp [alloc.vec.Vec.new]
  rw [Spec.Bandersnatch.squeeze_eq]
  refine ⟨?_, by simp [hr, hnew]⟩
  rw [hr, hnew]
  simp only [List.nil_append, List.drop_zero, Nat.sub_zero]
  simp only [toBytes] at hout hseed ⊢
  rw [List.map_take, hout, hnew]
  simp only [List.map_nil, List.nil_append, Nat.sub_zero]
  rw [show blocks.val = (n.val + 63) / 64 by rw [hblocks, hi], List.range_eq_range']
  congr 3
  funext k
  rw [hseed, deref_val, hm1, hm, hs]
  simp [suite_id_bytes]

end Refines.JamBandersnatch
