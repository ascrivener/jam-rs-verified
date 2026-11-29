import Refines.JamBandersnatch.Thin
import Spec.Pedersen

/-! # Pedersen VRF (`crates/jam-bandersnatch/src/pedersen.rs`)

The Rust Pedersen VRF proof decoding and verification equal jam-lean's `Pedersen.Proof.decode`
and `Pedersen.verify … .vectors` (VRF spec Draft 35 §4, GP v0.8.1), given that the SHA-512 parameter
computes jam-lean's SHA-512 (`Bridge.Sha512Refines`). The additional data's length is bounded so
that the transcript octets fit a `usize`. The ring VRF (`Refines.JamRing.Verify`) builds on it. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamBandersnatch

open jam_crypto_field (Sha512)
open jam_bandersnatch Refines.JamCryptoField Bridge JamCrypto.Bandersnatch Spec.Bandersnatch
  Spec.Pedersen

/-- The blinding base $B$ (`Reading.vectors`). -/
theorem blinding_base_spec :
    pedersen.blinding_base ⦃ P => PtRepr P (Pedersen.blindingBase .vectors) ⦄ := by
  unfold pedersen.blinding_base
  step with fr_from_int_spec (Std.Array.make 4#usize [3121529370336447809#u64, 15600011935099917622#u64,
    4787032623124093047#u64, 3717589538106194601#u64]) (by simp [limbsVal, Std.Array.make]; rw [q_eq]; norm_num) as ⟨f, hf⟩
  step with fr_from_int_spec (Std.Array.make 4#usize [1043083975960702443#u64, 8073942131173689680#u64,
    3485764211234375820#u64, 884518813686713695#u64]) (by simp [limbsVal, Std.Array.make]; rw [q_eq]; norm_num) as ⟨f1, hf1⟩
  step with of_affine_spec hf hf1 as ⟨P, hP⟩
  simp only [Std.Array.make] at hP
  norm_num at hP
  exact hP

/-- Decoded proof parts: the Rust's points and scalar limbs represent jam-lean's proof. -/
def OptPed (d : Option (edwards.Point × edwards.Point × edwards.Point × Std.Array U64 4#usize ×
    Std.Array U64 4#usize)) (v : Option Pedersen.Proof) : Prop :=
  match d, v with
  | none, none => True
  | some (pk, R, Ok, s, sb), some p =>
    PtRepr pk p.pkCom ∧ PtRepr R p.R ∧ PtRepr Ok p.Ok ∧ limbsVal s.val = p.s ∧ limbsVal sb.val = p.sb
  | _, _ => False

/-- proof_decode: the 160 octets decode as jam-lean's `Pedersen.Proof.decode`. -/
theorem proof_decode_spec (bs : Slice U8) :
    pedersen.proof_decode bs ⦃ d => OptPed d (Pedersen.Proof.decode (sbytes bs)) ⦄ := by
  unfold pedersen.proof_decode
  rw [Spec.Pedersen.decode_eq]
  by_cases hl : bs.length = 160
  · have h1 : ¬ (Slice.len bs != 160#usize) = true := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not]
      apply UScalar.eq_of_val_eq; simp [hl]
    have h2 : ((sbytes bs).length == 160) = true := by simp [hl]
    simp only [Bool.not_eq_true] at h1
    simp only [h1, Bool.false_eq_true, ↓reduceIte]
    rw [h2, ite_eq_left_of_eq_true _ _ (eq_self true), Option.bind_some]
    step with decode_at_spec bs 0#usize (by scalar_tac) as ⟨o, ho⟩
    rw [List.drop_zero] at ho
    generalize JamCrypto.Bandersnatch.decode ((sbytes bs).take 32) = D0 at ho ⊢
    cases o with
    | none =>
      cases D0 with
      | none => rw [Option.bind_none]; exact ret_ok trivial
      | some _ => exact absurd ho id
    | some PK =>
      cases D0 with
      | none => exact absurd ho id
      | some pk =>
      rw [Option.bind_some]
      step with decode_at_spec bs 32#usize (by scalar_tac) as ⟨o1, ho1⟩
      rw [← slice_eq] at ho1
      generalize JamCrypto.Bandersnatch.decode (JamCrypto.Modular.slice (sbytes bs) 32 32) = D1 at ho1 ⊢
      cases o1 with
      | none =>
        cases D1 with
        | none => rw [Option.bind_none]; exact ret_ok trivial
        | some _ => exact absurd ho1 id
      | some R =>
        cases D1 with
        | none => exact absurd ho1 id
        | some rp =>
        rw [Option.bind_some]
        step with decode_at_spec bs 64#usize (by scalar_tac) as ⟨o2, ho2⟩
        rw [← slice_eq] at ho2
        generalize JamCrypto.Bandersnatch.decode (JamCrypto.Modular.slice (sbytes bs) 64 32) = D2 at ho2 ⊢
        cases o2 with
        | none =>
          cases D2 with
          | none => rw [Option.bind_none]; exact ret_ok trivial
          | some _ => exact absurd ho2 id
        | some OK =>
          cases D2 with
          | none => exact absurd ho2 id
          | some okp =>
          rw [Option.bind_some]
          step with decode_scalar_at_spec bs 96#usize (by scalar_tac) as ⟨o3, ho3⟩
          rw [← slice_eq] at ho3
          by_cases hs : JamCrypto.Modular.leToNat (JamCrypto.Modular.slice (sbytes bs) 96 32) < r
          · simp only [hs, ite_true] at ho3
            obtain ⟨sv, rfl, hsv⟩ := ho3
            simp only
            step with decode_scalar_at_spec bs 128#usize (by scalar_tac) as ⟨o4, ho4⟩
            rw [← slice_eq] at ho4
            by_cases hsb : JamCrypto.Modular.leToNat (JamCrypto.Modular.slice (sbytes bs) 128 32) < r
            · simp only [hsb, ite_true] at ho4
              obtain ⟨sbv, rfl, hsbv⟩ := ho4
              simp only
              rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hs, hsb⟩)), Option.bind_some]
              exact ret_ok ⟨ho, ho1, ho2, hsv, hsbv⟩
            · simp only [hsb, ite_false] at ho4
              subst ho4
              simp only
              rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact fun h => hsb h.2)), Option.bind_none]
              exact ret_ok trivial
          · simp only [hs, ite_false] at ho3
            subst ho3
            simp only
            rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact fun h => hs h.1)), Option.bind_none]
            exact ret_ok trivial
  · have h1 : (Slice.len bs != 160#usize) = true := by
      rw [bne_iff_ne]; intro h; apply hl; have := congrArg UScalar.val h; simpa using this
    have h2 : ((sbytes bs).length == 160) = false := by simp [hl]
    simp only [h1, ↓reduceIte]
    rw [h2, ite_eq_right_of_eq_false _ _ Bool.false_eq_true, Option.bind_none]
    exact ret_ok trivial

/-- The challenge of a proof. -/
theorem proof_challenge_spec {H : Type} {inst : Sha512 H} (hH : Sha512Refines inst.sha512)
    {I O PK R OK : edwards.Point} {i o pk rp okp : JamCrypto.Point} (hI : PtRepr I i) (hO : PtRepr O o)
    (hPK : PtRepr PK pk) (hR : PtRepr R rp) (hOK : PtRepr OK okp)
    (ad : Slice U8) (hl : ad.length + 300 ≤ Usize.max) :
    pedersen.proof_challenge inst I O ad PK R OK ⦃ c =>
      limbsVal c.val = pedC i o (toBytes ad.val) pk rp okp ⦄ := by
  unfold pedersen.proof_challenge
  step as ⟨t, ht⟩
  step with push_u64_le_spec t 1#u64 (by simp [ht]; scalar_tac) as ⟨t1, ht1, ht1l⟩
  simp [ht] at ht1l
  step with encode_spec hI as ⟨a, ha⟩
  step as ⟨s, hs⟩
  step with push_all_spec t1 s (by simp [hs]; scalar_tac) as ⟨t2, ht2⟩
  step with encode_spec hO as ⟨a1, ha1⟩
  step as ⟨s1, hs1⟩
  step with push_all_spec t2 s1 (by simp [hs1, ht2, hs]; scalar_tac) as ⟨t3, ht3⟩
  step as ⟨i2, hi2⟩
  have ht3l : t3.length ≤ 73 := by simp [ht3, hs1, ht2, hs]; scalar_tac
  step with push_u64_le_spec t3 i2 (by scalar_tac) as ⟨t4, ht4, ht4l⟩
  step with push_all_spec t4 ad (by scalar_tac) as ⟨t5, ht5⟩
  step with encode_spec hPK as ⟨a2, ha2⟩
  step as ⟨s2, hs2⟩
  step with push_all_spec t5 s2 (by simp [hs2, ht5]; scalar_tac) as ⟨t6, ht6⟩
  step as ⟨t7, ht7⟩
  step with encode_spec hR as ⟨a3, ha3⟩
  step as ⟨s3, hs3⟩
  step with push_all_spec t7 s3 (by simp [hs3, ht7, ht6, hs2, ht5]; scalar_tac) as ⟨t8, ht8⟩
  step with encode_spec hOK as ⟨a4, ha4⟩
  step as ⟨s4, hs4⟩
  step with push_all_spec t8 s4 (by simp [hs4, ht8, hs3, ht7, ht6, hs2, ht5]; scalar_tac) as ⟨t9, ht9⟩
  apply WP.spec_mono (squeeze16_scalar hH (alloc.vec.Vec.deref t9)
    (by simp [Slice.length, ht9, hs4, ht8, hs3, ht7, ht6, hs2, ht5]; scalar_tac))
  intro c hc
  rw [hc, pedC, tags_eq.2.2.2.2]
  have hi2v : i2.val = ad.length := by rw [hi2, cast_u64_usize]; simp
  congr 3
  unfold pedT
  simp only [abytes] at ha ha1 ha2 ha3 ha4
  simp only [enc64_eq, toBytes, deref_val, List.map_append, ht9, ht8, ht7, ht6, ht5, ht4, ht3, ht2, ht1,
    hs, hs1, hs2, hs3, hs4, to_slice_val, ha, ha1, ha2, ha3, ha4, ht, hi2v, List.length_map, Slice.length]
  simp [pedersen.TAG_PEDERSEN_VRF, transcript.TAG_CHALLENGE, tags_eq.2.2.1, tag_eq]

/-- The final checks, computed with short-circuits. -/
theorem ped_tail {L0 R0 L1 R1 : edwards.Point} {l0 r0 l1 r1 : JamCrypto.Point} (h0 : PtRepr L0 l0)
    (h1 : PtRepr R0 r0) (h2 : PtRepr L1 l1) (h3 : PtRepr R1 r1) :
    (do
      let b3 ← edwards.valid L0
      if b3 then do
        let b4 ← edwards.valid R0
        if b4 then do
          let b5 ← edwards.valid L1
          if b5 then do
            let b6 ← edwards.valid R1
            if b6 then do
              let b7 ← edwards.eq L0 R0
              if b7 then edwards.eq L1 R1 else ok false
            else ok false
          else ok false
        else ok false
      else ok false) ⦃ b => b = (curve.valid l0 && curve.valid r0 && curve.valid l1 && curve.valid r1 &&
        curve.eq l0 r0 && curve.eq l1 r1) ⦄ := by
  step with valid_spec h0 as ⟨b, hb⟩; subst hb
  cases curve.valid l0
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]; exact ret_ok rfl
  simp only [↓reduceIte, Bool.true_and]
  step with valid_spec h1 as ⟨b, hb⟩; subst hb
  cases curve.valid r0
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]; exact ret_ok rfl
  simp only [↓reduceIte, Bool.true_and]
  step with valid_spec h2 as ⟨b, hb⟩; subst hb
  cases curve.valid l1
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]; exact ret_ok rfl
  simp only [↓reduceIte, Bool.true_and]
  step with valid_spec h3 as ⟨b, hb⟩; subst hb
  cases curve.valid r1
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]; exact ret_ok rfl
  simp only [↓reduceIte, Bool.true_and]
  step with eq_spec h0 h1 as ⟨b, hb⟩; subst hb
  cases curve.eq l0 r0
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]; exact ret_ok rfl
  exact eq_spec h2 h3

/-- **Pedersen VRF verification** (VRF spec Draft 35 §4.2, GP v0.8.1): the Rust `verify` of the
decoded parts returns jam-lean's `Pedersen.verify I O ad p .vectors`, given that the SHA-512
parameter computes jam-lean's SHA-512 and the additional data is short enough for the transcript
octets to fit a `usize`. -/
theorem pedersen_verify_spec {H : Type} {inst : Sha512 H} (hH : Sha512Refines inst.sha512)
    {I O PK R OK : edwards.Point} {i o : JamCrypto.Point} {p : Pedersen.Proof} (hI : PtRepr I i)
    (hO : PtRepr O o) (hPK : PtRepr PK p.pkCom) (hR : PtRepr R p.R) (hOK : PtRepr OK p.Ok)
    (s sb : Std.Array U64 4#usize) (hs : limbsVal s.val = p.s) (hsb : limbsVal sb.val = p.sb)
    (ad : Slice U8) (hl : ad.length + 300 ≤ Usize.max) :
    pedersen.verify inst I O ad PK R OK s sb ⦃ b =>
      b = Pedersen.verify i o (sbytes ad) p .vectors ⦄ := by
  unfold pedersen.verify
  rw [Spec.Pedersen.verify_eq]
  step with is_zero_spec hPK as ⟨b, hb⟩; subst hb
  cases hz0 : curve.isZero p.pkCom
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
    step with is_zero_spec hI as ⟨b1, hb1⟩; subst hb1
    cases hz1 : curve.isZero i
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      step with is_zero_spec hO as ⟨b2, hb2⟩; subst hb2
      cases hz2 : curve.isZero o
      · simp only [Bool.false_eq_true, ↓reduceIte]
        step with proof_challenge_spec hH hI hO hPK hR hOK ad hl as ⟨c, hc⟩
        step with smul_spec c hO as ⟨q0, hq0⟩
        step with add_spec hOK hq0 as ⟨l0, hl0⟩
        step with smul_spec s hI as ⟨r0, hr0⟩
        step with smul_spec c hPK as ⟨q1, hq1⟩
        step with add_spec hR hq1 as ⟨l1, hl1⟩
        step with smul_spec s G_repr as ⟨q2, hq2⟩
        step with blinding_base_spec as ⟨B, hB⟩
        step with smul_spec sb hB as ⟨q3, hq3⟩
        step with add_spec hq2 hq3 as ⟨r1, hr1⟩
        have e : toBytes ad.val = sbytes ad := rfl
        rw [hc, e] at hl0 hl1
        rw [hs] at hr0 hr1
        rw [hsb] at hr1
        unfold pedCheck
        exact ped_tail hl0 hr0 hl1 hr1
      · simp only [↓reduceIte]; exact ret_ok rfl
    · simp only [↓reduceIte, Bool.true_or]; exact ret_ok rfl
  · simp only [↓reduceIte, Bool.true_or]; exact ret_ok rfl

end Refines.JamBandersnatch
