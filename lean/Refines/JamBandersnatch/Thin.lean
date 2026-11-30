import Refines.JamBandersnatch.H2c

/-! # Thin VRF (`crates/jam-bandersnatch/src/thin.rs`)

The Rust Thin VRF verification and output equal jam-lean's `Thin.verify … .vectors` and
`Thin.vrfOutput`, given that the SHA-512 parameter computes jam-lean's SHA-512
(`Bridge.Sha512Refines`). Message and context lengths are bounded so that the octet vectors the
Rust builds fit a `usize`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamBandersnatch

open jam_crypto_field (Sha512)
open jam_bandersnatch Refines.JamCryptoField Bridge JamCrypto.Bandersnatch Spec.Bandersnatch

theorem G_repr : PtRepr edwards.G G := by
  rw [G_eq]; unfold edwards.G; refine ⟨?_, ?_, ?_, ?_⟩ <;> fr_const

theorem abytes_toBytes {n : Usize} (a : Std.Array U8 n) : abytes a = toBytes a.val := rfl

/-- The absorbed octets of the transcript. -/
theorem vrf_transcript_spec {Y I O : edwards.Point} {y i o : JamCrypto.Point} (hY : PtRepr Y y)
    (hI : PtRepr I i) (hO : PtRepr O o) (ad : Slice U8) (hl : ad.length + 200 ≤ Usize.max) :
    thin.vrf_transcript Y I O ad ⦃ t =>
      toBytes t.val = thinT y i o (toBytes ad.val) ∧ t.length ≤ ad.length + 145 ⦄ := by
  unfold thin.vrf_transcript
  step as ⟨t, ht⟩
  step with push_u64_le_spec t 2#u64 (by simp [ht]; scalar_tac) as ⟨t1, ht1, ht1l⟩
  step with encode_spec G_repr as ⟨a, ha⟩
  step as ⟨s, hs⟩
  step with push_all_spec t1 s (by simp [hs]; simp [ht] at ht1l; scalar_tac) as ⟨t2, ht2⟩
  step with encode_spec hY as ⟨a1, ha1⟩
  step as ⟨s1, hs1⟩
  step with push_all_spec t2 s1 (by simp [hs1, ht2, hs]; simp [ht] at ht1l; scalar_tac) as ⟨t3, ht3⟩
  step with encode_spec hI as ⟨a2, ha2⟩
  step as ⟨s2, hs2⟩
  step with push_all_spec t3 s2 (by simp [hs2, ht3, hs1, ht2, hs]; simp [ht] at ht1l; scalar_tac) as ⟨t4, ht4⟩
  step with encode_spec hO as ⟨a3, ha3⟩
  step as ⟨s3, hs3⟩
  step with push_all_spec t4 s3 (by simp [hs3, ht4, hs2, ht3, hs1, ht2, hs]; simp [ht] at ht1l; scalar_tac) as ⟨t5, ht5⟩
  step as ⟨i2, hi2⟩
  have ht5l : t5.length ≤ 137 := by
    simp [ht5, hs3, ht4, hs2, ht3, hs1, ht2, hs]; simp [ht] at ht1l; scalar_tac
  step with push_u64_le_spec t5 i2 (by scalar_tac) as ⟨t6, ht6, ht6l⟩
  step with push_all_spec t6 ad (by scalar_tac) as ⟨t7, ht7⟩
  refine ⟨?_, by simp [ht7]; scalar_tac⟩
  have hi2v : i2.val = ad.length := by rw [hi2, cast_u64_usize]; simp
  unfold thinT
  simp only [abytes] at ha ha1 ha2 ha3
  simp only [enc64_eq, toBytes, List.map_append, ht7, ht6, ht5, ht4, ht3, ht2, ht1, hs, hs1, hs2, hs3,
    to_slice_val, ha, ha1, ha2, ha3, ht, hi2v, List.length_map, Slice.length]
  simp [transcript.TAG_THIN_VRF, tags_eq.1]

theorem r_big : 256 ^ 16 < r := by rw [r_eq]; norm_num

/-- The first 16 squeezed octets as a scalar: `decScalarMod` of them. -/
theorem squeeze16_scalar {H : Type} {inst : Sha512 H} (hH : Sha512Refines inst.sha512)
    (m : Slice U8) (hl : m.length + 27 ≤ Usize.max) :
    (do let h ← transcript.squeeze inst m 16#usize
        codec.decode_scalar16_at (alloc.vec.Vec.deref h) 0#usize) ⦃ z =>
      limbsVal z.val = Thin.decScalarMod ((Thin.Transcript.mk (toBytes m.val)).squeeze 16) ⦄ := by
  step with squeeze_spec hH m 16#usize hl (by scalar_tac) as ⟨h, hh, _⟩
  have hhl : h.length = 16 := by
    have := congrArg List.length hh
    rw [squeeze_length] at this; simpa using this
  step with decode_scalar16_at_spec (alloc.vec.Vec.deref h) 0#usize (by simp [Slice.length]; scalar_tac) as ⟨z, hz⟩
  rw [hz, Thin.decScalarMod]
  have e : ((sbytes (alloc.vec.Vec.deref h)).drop 0).take 16 = toBytes h.val := by
    simp only [sbytes_def, deref_val]
    simp [List.take_of_length_le, hhl]
  rw [e, hh, Nat.mod_eq_of_lt]
  rw [← hh]
  calc JamCrypto.Modular.leToNat (toBytes h.val) = leU8 h.val := leToNat_map _
    _ < 256 ^ h.val.length := leU8_lt _
    _ = 256 ^ 16 := by rw [show h.val.length = 16 from hhl]
    _ < r := r_big

theorem delinearize_spec {H : Type} {inst : Sha512 H} (hH : Sha512Refines inst.sha512)
    (t : Slice U8) (hl : t.length + 28 ≤ Usize.max) :
    thin.delinearize inst t ⦃ z => limbsVal z.val = thinZ (toBytes t.val) ⦄ := by
  unfold thin.delinearize
  step with push_all_spec (alloc.vec.Vec.new U8) t (by simp) as ⟨tz, htz⟩
  step as ⟨tz1, htz1⟩
  apply WP.spec_mono (squeeze16_scalar hH (alloc.vec.Vec.deref tz1) (by simp [Slice.length, htz1, htz]; scalar_tac))
  intro z hz
  rw [hz, thinZ, tags_eq.2.2.2.2]
  simp [toBytes, htz1, htz, transcript.TAG_DELINEARIZE, tags_eq.2.1]

theorem challenge_spec {H : Type} {inst : Sha512 H} (hH : Sha512Refines inst.sha512)
    {R : edwards.Point} {rp : JamCrypto.Point} (hR : PtRepr R rp)
    (t : Slice U8) (hl : t.length + 60 ≤ Usize.max) :
    thin.challenge inst R t ⦃ c => limbsVal c.val = thinC rp (toBytes t.val) ⦄ := by
  unfold thin.challenge
  step with push_all_spec (alloc.vec.Vec.new U8) t (by simp) as ⟨tc, htc⟩
  step as ⟨tc1, htc1⟩
  step with encode_spec hR as ⟨a, ha⟩
  step as ⟨s, hs⟩
  step with push_all_spec tc1 s (by simp [hs, htc1, htc]; scalar_tac) as ⟨tc2, htc2⟩
  apply WP.spec_mono (squeeze16_scalar hH (alloc.vec.Vec.deref tc2) (by simp [Slice.length, htc2, htc1, htc, hs]; scalar_tac))
  intro c hc
  rw [hc, thinC, tags_eq.2.2.2.2]
  simp only [abytes] at ha
  simp [toBytes, htc2, htc1, htc, hs, ha, transcript.TAG_CHALLENGE, tags_eq.2.2.1]

/-- Decoded signature parts: the Rust's points and scalar limbs represent jam-lean's. -/
def OptDec (d : Option (edwards.Point × edwards.Point × Std.Array U64 4#usize))
    (v : Option (JamCrypto.Point × JamCrypto.Point × Nat)) : Prop :=
  match d, v with
  | none, none => True
  | some (O, R, s), some (o, rp, sv) => PtRepr O o ∧ PtRepr R rp ∧ limbsVal s.val = sv
  | _, _ => False

/-- thin_decode: the 96 octets decode as jam-lean's `thinDecode`. -/
theorem thin_decode_spec (sig : Slice U8) :
    thin.thin_decode sig ⦃ d => OptDec d (Thin.thinDecode (sbytes sig)) ⦄ := by
  unfold thin.thin_decode
  rw [thinDecode_eq]
  by_cases hl : sig.length = 96
  · have h1 : ¬ (Slice.len sig != 96#usize) = true := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not]
      apply UScalar.eq_of_val_eq; simp [hl]
    have h2 : ((sbytes sig).length == 96) = true := by simp [hl]
    simp only [Bool.not_eq_true] at h1
    simp only [h1, Bool.false_eq_true, ↓reduceIte]
    rw [h2, ite_eq_left_of_eq_true _ _ (eq_self true), Option.bind_some]
    step with decode_at_spec sig 0#usize (by scalar_tac) as ⟨o, ho⟩
    rw [List.drop_zero] at ho
    generalize JamCrypto.Bandersnatch.decode ((sbytes sig).take 32) = D0 at ho ⊢
    cases o with
    | none =>
      cases D0 with
      | none => rw [Option.bind_none]; exact ret_ok trivial
      | some _ => exact absurd ho id
    | some O =>
      cases D0 with
      | none => exact absurd ho id
      | some o0 =>
      rw [Option.bind_some]
      step with decode_at_spec sig 32#usize (by scalar_tac) as ⟨o2, ho2⟩
      rw [← slice_eq] at ho2
      generalize JamCrypto.Bandersnatch.decode (JamCrypto.Modular.slice (sbytes sig) 32 32) = D1 at ho2 ⊢
      cases o2 with
      | none =>
        cases D1 with
        | none => rw [Option.bind_none]; exact ret_ok trivial
        | some _ => exact absurd ho2 id
      | some R =>
        cases D1 with
        | none => exact absurd ho2 id
        | some r0 =>
        rw [Option.bind_some]
        step with decode_scalar_at_spec sig 64#usize (by scalar_tac) as ⟨o3, ho3⟩
        rw [← slice_eq] at ho3
        by_cases hs : JamCrypto.Modular.leToNat (JamCrypto.Modular.slice (sbytes sig) 64 32) < r
        · simp only [hs, ite_true] at ho3
          obtain ⟨sv, rfl, hsv⟩ := ho3
          rw [ite_eq_left_of_eq_true _ _ (eq_true hs), Option.bind_some]
          exact ret_ok ⟨ho, ho2, hsv⟩
        · simp only [hs, ite_false] at ho3
          subst ho3
          rw [ite_eq_right_of_eq_false _ _ (eq_false hs), Option.bind_none]
          exact ret_ok trivial
  · have h1 : (Slice.len sig != 96#usize) = true := by
      rw [bne_iff_ne]; intro h; apply hl; have := congrArg UScalar.val h; simpa using this
    have h2 : ((sbytes sig).length == 96) = false := by simp [hl]
    simp only [h1, ↓reduceIte]
    rw [h2, ite_eq_right_of_eq_false _ _ Bool.false_eq_true, Option.bind_none]
    exact ret_ok trivial

/-- `valid lhs && valid rhs && eq lhs rhs`, computed with short-circuits. -/
theorem thin_eq_tail {lhs rhs : edwards.Point} {L R : JamCrypto.Point} (hL : PtRepr lhs L)
    (hR : PtRepr rhs R) :
    (do
      let b ← edwards.valid lhs
      if b then do
        let b1 ← edwards.valid rhs
        if b1 then edwards.eq lhs rhs else ok false
      else ok false) ⦃ b => b = thinEq L R ⦄ := by
  unfold thinEq
  step with valid_spec hL as ⟨b, hb⟩
  subst hb
  cases curve.valid L
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]; exact ret_ok rfl
  · simp only [↓reduceIte, Bool.true_and]
    step with valid_spec hR as ⟨b1, hb1⟩
    subst hb1
    cases curve.valid R
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]; exact ret_ok rfl
    · simp only [↓reduceIte, Bool.true_and]
      exact eq_spec hL hR

/-- The proof equation of the decoded parts. -/
theorem check_spec {H : Type} {inst : Sha512 H} (hH : Sha512Refines inst.sha512)
    {Y I O R : edwards.Point} {y i o rp : JamCrypto.Point} (hY : PtRepr Y y) (hI : PtRepr I i)
    (hO : PtRepr O o) (hR : PtRepr R rp) (s : Std.Array U64 4#usize) (sv : Nat)
    (hs : limbsVal s.val = sv) (msg : Slice U8) (hl : msg.length + 205 ≤ Usize.max) :
    thin.check inst Y I O R s msg ⦃ b => b = thinCheck y i o rp sv (thinT y i o (toBytes msg.val)) ⦄ := by
  unfold thin.check
  step with vrf_transcript_spec hY hI hO msg (by scalar_tac) as ⟨t, ht, htl⟩
  step with delinearize_spec hH (alloc.vec.Vec.deref t) (by simp [Slice.length]; scalar_tac) as ⟨z, hz⟩
  step with smul_spec z hI as ⟨p, hp⟩
  step with add_spec G_repr hp as ⟨im, him⟩
  step with smul_spec z hO as ⟨p1, hp1⟩
  step with add_spec hY hp1 as ⟨om, hom⟩
  step with challenge_spec hH hR (alloc.vec.Vec.deref t) (by simp [Slice.length]; scalar_tac) as ⟨c, hc⟩
  step with smul_spec s him as ⟨lhs, hlhs⟩
  step with smul_spec c hom as ⟨p2, hp2⟩
  step with add_spec hR hp2 as ⟨rhs, hrhs⟩
  rw [deref_val, ht] at hz hc
  rw [hz] at hlhs hrhs
  rw [hc, hz, hs] at *
  unfold thinCheck
  exact thin_eq_tail hlhs hrhs

theorem optCase_none {α : Type} (k : α → Bool) : optCase none k = false := rfl
theorem optCase_some {α : Type} (a : α) (k : α → Bool) : optCase (some a) k = k a := rfl

/-- **Thin VRF verification** (GP v0.8.1 Appendix G): the Rust `verify` returns jam-lean's
`Thin.verify key ctx msg sig .vectors`, given that the SHA-512 parameter computes jam-lean's
SHA-512 and the context and message are short enough for the octet vectors built from them to fit
a `usize`. -/
theorem verify_spec {H : Type} {inst : Sha512 H} (hH : Sha512Refines inst.sha512)
    (key ctx msg sig : Slice U8) (hc : ctx.length + 156 ≤ Usize.max)
    (hm : msg.length + 205 ≤ Usize.max) :
    thin.verify inst key ctx msg sig ⦃ b =>
      b = Thin.verify (sbytes key) (sbytes ctx) (sbytes msg) (sbytes sig) .vectors ⦄ := by
  unfold thin.verify
  rw [verify_eq]
  by_cases hl : key.length = 32
  · have h1 : ¬ (Slice.len key != 32#usize) = true := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not]
      apply UScalar.eq_of_val_eq; simp [hl]
    have h2 : (sbytes key).length = 32 := by simp [hl]
    simp only [Bool.not_eq_true] at h1
    simp only [h1, Bool.false_eq_true, ↓reduceIte]
    rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
    step with decode_at_spec key 0#usize (by scalar_tac) as ⟨oy, hoy⟩
    rw [List.drop_zero, List.take_of_length_le (by rw [h2])] at hoy
    generalize JamCrypto.Bandersnatch.decode (sbytes key) = D0 at hoy ⊢
    cases oy with
    | none =>
      cases D0 with
      | none => rw [optCase_none]; exact ret_ok rfl
      | some _ => exact absurd hoy id
    | some Y =>
      cases D0 with
      | none => exact absurd hoy id
      | some y =>
      rw [optCase_some]
      step with thin_decode_spec sig as ⟨d, hd⟩
      generalize Thin.thinDecode (sbytes sig) = TD at hd ⊢
      cases d with
      | none =>
        cases TD with
        | none => rw [optCase_none]; exact ret_ok rfl
        | some _ => exact absurd hd id
      | some dd =>
        cases TD with
        | none => exact absurd hd id
        | some tv =>
        obtain ⟨O, R, sl⟩ := dd
        obtain ⟨o, rp, sv⟩ := tv
        obtain ⟨hO, hR, hsv⟩ := hd
        rw [optCase_some]
        simp only
        step with hash_to_curve_spec hH ctx (by scalar_tac) as ⟨oi, hoi⟩
        have e : toBytes ctx.val = sbytes ctx := rfl
        rw [e] at hoi
        generalize Thin.hashToCurve (sbytes ctx) .vectors = HI at hoi ⊢
        cases oi with
        | none =>
          cases HI with
          | none => rw [optCase_none]; exact ret_ok rfl
          | some _ => exact absurd hoi id
        | some I =>
          cases HI with
          | none => exact absurd hoi id
          | some i =>
          rw [optCase_some]
          step with is_zero_spec hoy as ⟨b, hb⟩
          subst hb
          cases hy0 : curve.isZero y
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
            step with is_zero_spec hoi as ⟨b1, hb1⟩
            subst hb1
            cases hi0 : curve.isZero i
            · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
              step with is_zero_spec hO as ⟨b2, hb2⟩
              subst hb2
              cases ho0 : curve.isZero o
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have e2 : toBytes msg.val = sbytes msg := rfl
                rw [← e2]
                exact check_spec hH hoy hoi hO hR sl sv hsv msg hm
              · simp only [↓reduceIte]; exact ret_ok rfl
            · simp only [↓reduceIte, Bool.true_or]; exact ret_ok rfl
          · simp only [↓reduceIte, Bool.true_or]; exact ret_ok rfl
  · have h1 : (Slice.len key != 32#usize) = true := by
      rw [bne_iff_ne]; intro h; apply hl; have := congrArg UScalar.val h; simpa using this
    have h2 : ¬ (sbytes key).length = 32 := by simpa using hl
    simp only [h1, ↓reduceIte]
    rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
    exact ret_ok rfl

/-! ## Output -/

theorem copy32_loop_spec (h : alloc.vec.Vec U8) (out : Std.Array U8 32#usize) (j : Usize)
    (hj : j.val ≤ 32) (hh : 32 ≤ h.length) (hinv : out.val.take j.val = h.val.take j.val) :
    thin.output_of_octets_loop h out j ⦃ r => r.val = h.val.take 32 ⦄ := by
  unfold thin.output_of_octets_loop
  split
  · step as ⟨b, hb⟩
    step as ⟨a, ha⟩
    step as ⟨j1, hj1⟩
    apply copy32_loop_spec h a j1 (by scalar_tac) hh
    rw [ha, hj1]
    have hjl : j.val < out.val.length := by simp; scalar_tac
    rw [Std.Array.set_val_eq, List.take_add_one, List.take_add_one, List.take_set_of_le (le_refl _), hinv,
      List.getElem?_set_self hjl, hb]
    simp only [List.getElem?_eq_getElem (show j.val < h.val.length by scalar_tac)]
  · have : j.val = 32 := by scalar_tac
    have hl : out.val.length = 32 := by simp
    rw [this] at hinv
    rw [← hinv, List.take_of_length_le (by rw [hl])]
    exact ret_ok rfl
termination_by 32 - j.val
decreasing_by scalar_decr_tac

theorem output_of_octets_spec {H : Type} {inst : Sha512 H} (hH : Sha512Refines inst.sha512)
    (enc : Slice U8) (hl : enc.length + 28 ≤ Usize.max) :
    thin.output_of_octets inst enc ⦃ r =>
      abytes r = (Thin.Transcript.mk ([Thin.tagPointToHash] ++ toBytes enc.val)).squeeze 32 ⦄ := by
  unfold thin.output_of_octets
  step as ⟨t, ht⟩
  step with push_all_spec t enc (by simp [ht]; scalar_tac) as ⟨t1, ht1⟩
  step with squeeze_spec hH (alloc.vec.Vec.deref t1) 32#usize (by simp [Slice.length, ht1, ht]; scalar_tac)
    (by scalar_tac) as ⟨h, hh, _⟩
  have hhl : h.length = 32 := by
    have := congrArg List.length hh
    rw [squeeze_length] at this; simpa using this
  step with copy32_loop_spec h (Std.Array.repeat 32#usize 0#u8) 0#usize (by simp) (by scalar_tac) (by simp) as ⟨r, hr⟩
  rw [abytes_toBytes, hr, List.take_of_length_le (by rw [show h.val.length = 32 from hhl]), hh]
  simp [toBytes, ht1, ht, transcript.TAG_POINT_TO_HASH, tags_eq.2.2.2.1]

theorem head_loop_spec (sig : Slice U8) (n : Usize) (head : alloc.vec.Vec U8) (j : Usize)
    (hj : j.val ≤ n.val) (hn : n.val ≤ sig.length) (hlen : head.length + (n.val - j.val) ≤ Usize.max) :
    thin.output_loop sig n head j ⦃ r => r.val = head.val ++ (sig.val.drop j.val).take (n.val - j.val) ⦄ := by
  unfold thin.output_loop
  split
  · step as ⟨b, hb⟩
    step as ⟨head1, hh1⟩
    step as ⟨j1, hj1⟩
    step with head_loop_spec sig n head1 j1 (by scalar_tac) hn (by simp [hh1]; scalar_tac) as ⟨r, hr⟩
    rw [hr, hh1, hj1, List.drop_eq_getElem_cons (show j.val < sig.val.length by scalar_tac),
      show n.val - j.val = (n.val - (j.val + 1)) + 1 by scalar_tac, List.take_succ_cons]
    simp [hb]
  · have : n.val - j.val = 0 := by scalar_tac
    simp [this]
termination_by n.val - j.val
decreasing_by scalar_decr_tac

/-- **The VRF output** $\mathcal{Y}$ (GP v0.8.1 Appendix G): the Rust `output` returns jam-lean's
`Thin.vrfOutput sig`, given that the SHA-512 parameter computes jam-lean's SHA-512. -/
theorem output_spec {H : Type} {inst : Sha512 H} (hH : Sha512Refines inst.sha512) (sig : Slice U8) :
    thin.output inst sig ⦃ r => abytes r = Thin.vrfOutput (sbytes sig) ⦄ := by
  unfold thin.output
  simp only
  obtain ⟨n, hN, hn'⟩ : ∃ n : Usize, (if sig.len < 32#usize then ok sig.len else ok 32#usize) = ok n ∧
      n.val = min sig.length 32 := by
    split
    · rename_i hc; exact ⟨_, rfl, by simp at hc ⊢; omega⟩
    · rename_i hc; exact ⟨_, rfl, by simp at hc ⊢; omega⟩
  rw [hN]
  step with head_loop_spec sig n (alloc.vec.Vec.new U8) 0#usize (by simp) (by scalar_tac) (by simp; scalar_tac) as ⟨head, hhead⟩
  have hb : sbytes (alloc.vec.Vec.deref head) = (sbytes sig).take 32 := by
    simp only [sbytes_def, deref_val, hhead, hn']
    simp [List.map_take, Nat.min_comm]
  step with decode_on_curve_spec (alloc.vec.Vec.deref head) as ⟨o, ho⟩
  rw [hb] at ho
  rw [vrfOutput_eq]
  generalize JamCrypto.Bandersnatch.decodeOnCurve ((sbytes sig).take 32) = DC at ho ⊢
  cases o with
  | none =>
    cases DC with
    | none =>
      simp only
      apply WP.spec_mono (output_of_octets_spec hH (alloc.vec.Vec.deref head) (by simp [Slice.length, hhead, hn']; scalar_tac))
      intro r hr
      rw [hr]
      congr 3
    | some _ => exact absurd ho id
  | some O =>
    cases DC with
    | none => exact absurd ho id
    | some op =>
    simp only
    step with encode_spec ho as ⟨a, ha⟩
    step as ⟨s1, hs1⟩
    apply WP.spec_mono (output_of_octets_spec hH s1 (by simp [hs1]; scalar_tac))
    intro r hr
    rw [hr, hs1, to_slice_val, ← abytes_toBytes, ha]

/-! ## The SHA-512 hypothesis is satisfiable

`Bridge.sha512Inst` (jam-lean's own hash as a Rust trait instance) meets `Sha512Refines`, so the
theorems above apply to it. -/

theorem hash_to_curve_model (data : Slice U8) (hl : data.length + 156 ≤ Usize.max) :
    h2c.hash_to_curve Bridge.sha512Inst data ⦃ o =>
      OptPt o (Thin.hashToCurve (toBytes data.val) .vectors) ⦄ :=
  hash_to_curve_spec sha512Refines_model data hl

theorem verify_model (key ctx msg sig : Slice U8) (hc : ctx.length + 156 ≤ Usize.max)
    (hm : msg.length + 205 ≤ Usize.max) :
    thin.verify Bridge.sha512Inst key ctx msg sig ⦃ b =>
      b = Thin.verify (sbytes key) (sbytes ctx) (sbytes msg) (sbytes sig) .vectors ⦄ :=
  verify_spec sha512Refines_model key ctx msg sig hc hm

theorem output_model (sig : Slice U8) :
    thin.output Bridge.sha512Inst sig ⦃ r => abytes r = Thin.vrfOutput (sbytes sig) ⦄ :=
  output_spec sha512Refines_model sig

end Refines.JamBandersnatch
