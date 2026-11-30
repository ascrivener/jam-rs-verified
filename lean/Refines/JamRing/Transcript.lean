import Refines.JamRing.Root
import Refines.JamBandersnatch.H2c
import Bridge.Shake128

/-! # The ring proof's transcript (`crates/jam-ring/src/verify.rs`) against jam-lean's `Ring.Transcript`

`TRel T t`: the Rust transcript `T` holds jam-lean's `t`: the octets written so far (jam-lean keeps
them reversed), and the length of the open write. Each operation is proved against jam-lean's, with
the octet vector's length bounded so pushes cannot overflow. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamRing

open Refines.JamBandersnatch (ret_ok)

open jam_ring jam_crypto_field Refines.JamCryptoField Refines.JamBls12381 Spec.RingVerify Bridge

theorem vpush_all_loop_spec (v : alloc.vec.Vec U8) (s : Slice U8) (i : Usize)
    (hi : i.val ≤ s.length) (hlen : v.length + (s.length - i.val) ≤ Usize.max) :
    verify.push_all_loop v s i ⦃ r => r.val = v.val ++ s.val.drop i.val ⦄ := by
  unfold verify.push_all_loop
  simp only
  split
  · step as ⟨b, hb⟩
    step as ⟨v1, hv1⟩
    step as ⟨i3, hi3⟩
    step with vpush_all_loop_spec v1 s i3 (by scalar_tac) (by simp [hv1]; scalar_tac) as ⟨r, hr⟩
    rw [hr, hv1, hi3, List.drop_eq_getElem_cons (show i.val < s.val.length by scalar_tac)]
    simp [hb]
  · have : i.val = s.length := by scalar_tac
    simp [this, List.drop_of_length_le]
termination_by s.length - i.val
decreasing_by scalar_decr_tac

@[step] theorem vpush_all_spec (v : alloc.vec.Vec U8) (s : Slice U8)
    (hlen : v.length + s.length ≤ Usize.max) :
    verify.push_all v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  unfold verify.push_all
  step with vpush_all_loop_spec v s 0#usize (by simp) (by simpa using hlen) as ⟨r, hr⟩
  simpa using hr

/-- The Rust transcript holds jam-lean's. -/
def TRel (T : verify.Transcript) (t : JamCrypto.Ring.Transcript) : Prop :=
  bytes T.buf = t.rev.reverse ∧ t.length = (if T.open then some T.len.val else none) ∧
    T.len.val ≤ T.buf.length

theorem u8_cast_byte (x : Usize) (hx : x.val < 256) :
    UInt8.ofNat (UScalar.cast .U8 x).val = UInt8.ofNat x.val := by
  rw [UScalar.cast_val_eq]; congr 1; simp; omega

theorem separate_spec {T : verify.Transcript} {t : JamCrypto.Ring.Transcript} (h : TRel T t)
    (hb : T.buf.length + 4 ≤ Usize.max) :
    verify.separate T ⦃ T' => TRel T' t.separate ∧ T'.buf.length ≤ T.buf.length + 4 ∧ T'.open = false ⦄ := by
  obtain ⟨hbuf, hlen, hle⟩ := h
  unfold verify.separate
  split
  · rename_i ho
    rw [ho] at hlen; simp only [ite_true] at hlen
    rw [separate_some t _ hlen]
    have h24 : (24#i32).val < (System.Platform.numBits : Int) := by
      rcases System.Platform.numBits_eq with h | h <;> simp [h]
    have h16 : (16#i32).val < (System.Platform.numBits : Int) := by
      rcases System.Platform.numBits_eq with h | h <;> simp [h]
    have h8 : (8#i32).val < (System.Platform.numBits : Int) := by
      rcases System.Platform.numBits_eq with h | h <;> simp [h]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨v, hv⟩
    have hvl : (v.val : List U8).length = T.buf.val.length + 1 := by rw [hv]; simp
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨v1, hv1⟩
    have hvl1 : (v1.val : List U8).length = T.buf.val.length + 2 := by rw [hv1]; simp [hvl]
    step as ⟨i6, hi6⟩
    step as ⟨i7, hi7⟩
    step as ⟨i8, hi8⟩
    step as ⟨v2, hv2⟩
    have hvl2 : (v2.val : List U8).length = T.buf.val.length + 3 := by rw [hv2]; simp [hvl1]
    step as ⟨i9, hi9⟩
    step as ⟨i10, hi10⟩
    step as ⟨v3, hv3⟩
    have hvl3 : (v3.val : List U8).length = T.buf.val.length + 4 := by rw [hv3]; simp [hvl2]
    refine ⟨?_, ?_⟩
    swap
    · simp only [alloc.vec.Vec.length, hvl3]; simp
    unfold TRel
    refine ⟨?_, rfl, by simp⟩
    simp only [bytes] at hbuf ⊢
    rw [hv3, hv2, hv1, hv]
    simp only [List.map_append, List.map_cons, List.map_nil, hbuf, List.append_assoc, List.cons_append,
      List.nil_append, List.reverse_cons, List.reverse_nil]
    rw [hi2, hi5, hi8, hi10, u8_cast_byte i1 (by omega), u8_cast_byte i4 (by omega),
      u8_cast_byte i7 (by omega), u8_cast_byte i9 (by omega), hi1, hi, hi4, hi3, hi7, hi6, hi9]
  · rename_i ho
    simp only [Bool.not_eq_true] at ho
    rw [ho] at hlen; simp only [Bool.false_eq_true, ite_false] at hlen
    rw [separate_none t hlen]
    exact ret_ok ⟨⟨hbuf, by rw [hlen, ho]; rfl, hle⟩, by omega, ho⟩

theorem write_spec {T : verify.Transcript} {t : JamCrypto.Ring.Transcript} (h : TRel T t) (s : Slice U8)
    (hb : T.buf.length + s.length ≤ Usize.max) :
    verify.write T s ⦃ T' => TRel T' (t.write (sbytes s)) ∧ T'.buf.length = T.buf.length + s.length ⦄ := by
  obtain ⟨hbuf, hlen, hle⟩ := h
  unfold verify.write
  step with vpush_all_spec T.buf s hb as ⟨v, hv⟩
  have hvl : (v.val : List U8).length = T.buf.val.length + s.val.length := by rw [hv]; simp
  have hrev : bytes v = (t.write (sbytes s)).rev.reverse := by
    rw [write_rev, List.reverse_append, List.reverse_reverse, ← hbuf]
    simp only [bytes, sbytes, hv, List.map_append]
  by_cases ho : T.open
  · simp only [ho, ite_true] at hlen ⊢
    step as ⟨i1, hi1⟩
    refine ⟨⟨hrev, ?_, ?_⟩, ?_⟩
    · rw [write_length, hlen]; simp [hi1]
    · simp only [alloc.vec.Vec.length, hvl, hi1]; simp; omega
    · simp only [alloc.vec.Vec.length, hvl]
  · simp only [Bool.not_eq_true] at ho
    simp only [ho, Bool.false_eq_true, ite_false] at hlen ⊢
    step as ⟨i1, hi1⟩
    refine ⟨⟨hrev, ?_, ?_⟩, ?_⟩
    · rw [write_length, hlen]; simp [hi1]
    · simp only [alloc.vec.Vec.length, hvl, hi1]; simp
    · simp only [alloc.vec.Vec.length, hvl]

theorem label_spec {T : verify.Transcript} {t : JamCrypto.Ring.Transcript} (h : TRel T t) (s : Slice U8)
    (hb : T.buf.length + s.length + 8 ≤ Usize.max) :
    verify.label T s ⦃ T' => TRel T' (t.label (sbytes s)) ∧ T'.buf.length ≤ T.buf.length + s.length + 8 ⦄ := by
  unfold verify.label
  step with separate_spec h (by omega) as ⟨T1, h1, hl1, _⟩
  step with write_spec h1 s (by omega) as ⟨T2, h2, hl2⟩
  step with separate_spec h2 (by omega) as ⟨T3, h3, hl3, _⟩
  exact ⟨by rw [label_eq]; exact h3, by omega⟩

theorem new_transcript_spec (s : Slice U8) (hb : s.length + 8 ≤ Usize.max) :
    verify.new_transcript s ⦃ T => TRel T (JamCrypto.Ring.Transcript.new (sbytes s)) ∧
      T.buf.length ≤ s.length + 8 ⦄ := by
  unfold verify.new_transcript
  have h0 : TRel { buf := alloc.vec.Vec.new U8, «open» := false, len := 0#usize } ({} : JamCrypto.Ring.Transcript) :=
    ⟨by simp [bytes], by simp, by simp⟩
  step with label_spec h0 s (by simp; omega) as ⟨T, hT, hl⟩
  exact ⟨by rw [new_eq]; exact hT, by simpa using hl⟩

theorem challenge_arr : sbytes (Std.Array.to_slice verify.CHALLENGE) = "challenge".toUTF8.toList := by
  rw [labels_eq.2.2.2.2.2.2.2.2.2.2.2.2.1]
  simp [sbytes, verify.CHALLENGE, Std.Array.make]

theorem challenge_spec {K : Type} {inst : jam_hash.Shake128 K} (hK : Shake128Refines inst.shake128)
    {T : verify.Transcript} {t : JamCrypto.Ring.Transcript} (h : TRel T t) (l : Slice U8) (n : Usize)
    (hb : T.buf.length + l.length + 25 ≤ Usize.max) :
    verify.challenge inst T l n ⦃ r => bytes r.1 = (t.challenge (sbytes l) n.val).1 ∧
      TRel r.2 (t.challenge (sbytes l) n.val).2 ∧ r.2.buf.length ≤ T.buf.length + l.length + 25 ⦄ := by
  unfold verify.challenge
  step with label_spec h l (by omega) as ⟨T1, h1, hl1⟩
  step as ⟨s, hs⟩
  have hsl : s.length = 9 := by rw [hs]; simp
  step with write_spec h1 s (by omega) as ⟨T2, h2, hl2⟩
  obtain ⟨out, hout, hbo⟩ := hK (alloc.vec.Vec.deref T2.buf) n
  simp only [hout]
  step with separate_spec h2 (by omega) as ⟨T3, h3, hl3, _⟩
  rw [challenge_eq]
  have hsb : sbytes s = "challenge".toUTF8.toList := by rw [hs]; exact challenge_arr
  rw [hsb] at h2 h3
  refine ⟨?_, h3, by omega⟩
  rw [hbo]
  congr 1
  rw [← h2.1]
  simp [sbytes, bytes, Refines.JamBandersnatch.deref_val]

theorem fr_challenge_spec {K : Type} {inst : jam_hash.Shake128 K} (hK : Shake128Refines inst.shake128)
    {T : verify.Transcript} {t : JamCrypto.Ring.Transcript} (h : TRel T t) (l : Slice U8) (L : String)
    (hL : sbytes l = L.toUTF8.toList) (hb : T.buf.length + l.length + 25 ≤ Usize.max) :
    verify.fr_challenge inst T l ⦃ r => FrRepr r.1 (JamCrypto.Ring.frChallenge t L).1 ∧
      TRel r.2 (JamCrypto.Ring.frChallenge t L).2 ∧ r.2.buf.length ≤ T.buf.length + l.length + 25 ⦄ := by
  unfold verify.fr_challenge
  step with challenge_spec hK h l 48#usize hb as ⟨bs, T1, h1, h2, h3⟩
  rw [hL] at h1 h2
  have hlen : bs.val.length = 48 := by
    have := congrArg List.length h1
    simp only [bytes, List.length_map, challenge_eq, shake128_length] at this
    exact this
  step with Refines.JamBandersnatch.field_from_be48_spec (alloc.vec.Vec.deref bs) 0#usize
    (by simp [Slice.length, Refines.JamBandersnatch.deref_val, hlen]) as ⟨f, hf⟩
  rw [frChallenge_eq]
  refine ⟨?_, h2, h3⟩
  dsimp only
  rw [← h1]
  have e : JamCrypto.Field.ofBE (bytes bs) = beU8 bs.val := by simp [bytes, ofBE_map]
  rw [e]
  simp only [Refines.JamBandersnatch.deref_val, List.drop_zero, List.take_of_length_le (le_of_eq hlen)] at hf
  exact Rq ▸ hf

theorem fr_challenges_loop_spec {K : Type} {inst : jam_hash.Shake128 K} (hK : Shake128Refines inst.shake128)
    (l : Slice U8) (L : String) (hL : sbytes l = L.toUTF8.toList) (n : Usize)
    (T : verify.Transcript) (out : alloc.vec.Vec fr.Fr) (i : Usize) (t : JamCrypto.Ring.Transcript)
    (A : Array Nat) (hT : TRel T t) (hA : FrVec out.val A) (hi : i.val ≤ n.val)
    (hb : T.buf.length + (n.val - i.val) * (l.length + 25) ≤ Usize.max)
    (hout : out.length + (n.val - i.val) ≤ Usize.max) :
    verify.fr_challenges_loop inst T l n out i ⦃ r =>
      FrVec r.1.val ((chStep L)^[n.val - i.val] (t, A)).2 ∧ TRel r.2 ((chStep L)^[n.val - i.val] (t, A)).1 ∧
      r.2.buf.length ≤ T.buf.length + (n.val - i.val) * (l.length + 25) ⦄ := by
  unfold verify.fr_challenges_loop
  split
  · rename_i hlt
    have hk : n.val - i.val = (n.val - (i.val + 1)) + 1 := by scalar_tac
    have hb1 : T.buf.length + l.length + 25 ≤ Usize.max := by
      have : 1 ≤ n.val - i.val := by scalar_tac
      nlinarith
    step with fr_challenge_spec hK hT l L hL hb1 as ⟨f, T1, hf, hT1, hl1⟩
    step as ⟨out1, hout1⟩
    step as ⟨i1, hi1⟩
    have hA1 : FrVec out1.val (A.push (JamCrypto.Ring.frChallenge t L).1) := by
      rw [hout1]; exact frVec_push hA hf
    step with fr_challenges_loop_spec hK l L hL n T1 out1 i1 _ _ hT1 hA1 (by scalar_tac)
      (by rw [hi1]; rw [hk] at hb; nlinarith) (by simp [hout1]; scalar_tac) as ⟨r, hr1, hr2, hr3⟩
    rw [hi1] at hr1 hr2 hr3
    rw [hk, Function.iterate_succ_apply]
    refine ⟨hr1, hr2, ?_⟩
    nlinarith
  · rename_i hge
    have : n.val - i.val = 0 := by scalar_tac
    rw [this]
    exact Refines.JamBandersnatch.ret_ok ⟨hA, hT, by simp⟩
termination_by n.val - i.val
decreasing_by scalar_decr_tac

/-- `n` challenges for the label `L` (jam-lean `frChallenges`). -/
theorem fr_challenges_spec {K : Type} {inst : jam_hash.Shake128 K} (hK : Shake128Refines inst.shake128)
    {T : verify.Transcript} {t : JamCrypto.Ring.Transcript} (h : TRel T t) (l : Slice U8) (L : String)
    (hL : sbytes l = L.toUTF8.toList) (n : Usize) (hn : n.val ≤ 8)
    (hb : T.buf.length + 8 * (l.length + 25) ≤ Usize.max) :
    verify.fr_challenges inst T l n ⦃ r => FrVec r.1.val (JamCrypto.Ring.frChallenges t L n.val).1.toArray ∧
      TRel r.2 (JamCrypto.Ring.frChallenges t L n.val).2 ∧ r.2.buf.length ≤ T.buf.length + 8 * (l.length + 25) ⦄ := by
  unfold verify.fr_challenges
  have hb' : T.buf.length + (n.val - 0) * (l.length + 25) ≤ Usize.max := by
    have : (n.val - 0) * (l.length + 25) ≤ 8 * (l.length + 25) := Nat.mul_le_mul_right _ (by omega)
    omega
  step with fr_challenges_loop_spec hK l L hL n T (alloc.vec.Vec.new fr.Fr) 0#usize t #[] h
    (by simpa using frVec_nil) (by simp) hb' (by simp; scalar_tac) as ⟨r, hr1, hr2, hr3⟩
  rw [frChallenges_eq]
  simp only [Nat.sub_zero, Array.toArray_toList] at hr1 hr2 hr3 ⊢
  refine ⟨hr1, hr2, ?_⟩
  have : n.val * (l.length + 25) ≤ 8 * (l.length + 25) := Nat.mul_le_mul_right _ hn
  omega

end Refines.JamRing
