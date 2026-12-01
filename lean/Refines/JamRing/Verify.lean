import Refines.JamRing.Transcript
import Refines.JamBandersnatch.Pedersen
import Spec.RingVerify

/-! # Ring VRF verification (`crates/jam-ring/src/verify.rs`) against jam-lean's `Ring.verify081`

Decoding of the ring proof, the transcript's challenges, the verifier's arithmetic and the KZG
check, and **`verify081_spec`**: under `Sha512Refines`, `Shake128Refines` and `SrsRepr`, the Rust
`verify081` returns jam-lean's `Ring.verify081 … .vectors`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamRing

open jam_ring jam_crypto_field Refines.JamCryptoField Refines.JamBls12381 Spec.RingVerify Bridge
open Refines.JamBandersnatch (ret_ok)

theorem ofLE_map (l : List U8) : JamCrypto.Field.ofLE (l.map fun b => UInt8.ofNat b.val) = leU8 l := by
  rw [Spec.Ring.ofLE_eq, ← List.map_reverse, Spec.Bls12381.ofBE_eq, List.foldl_map]
  rw [← beU8_reverse, beU8]
  apply List.foldl_ext
  intro acc b _
  rw [UInt8.toNat_ofNat_of_lt' (show b.val < 256 by scalar_tac)]; ring

/-! ## Decoding -/

theorem g1_at_loop_spec (bs : Slice U8) (off : Usize) (b : alloc.vec.Vec U8) (i : Usize)
    (hi : i.val ≤ 48) (hb : off.val + 48 ≤ bs.length) (hbl : b.length + (48 - i.val) ≤ Usize.max) :
    verify.g1_at_loop bs off b i ⦃ r => r.val = b.val ++ ((bs.val.drop (off.val + i.val)).take (48 - i.val)) ⦄ := by
  unfold verify.g1_at_loop
  split
  · step as ⟨i1, hi1⟩
    step as ⟨x, hx⟩
    step as ⟨b1, hb1⟩
    step as ⟨i3, hi3⟩
    step with g1_at_loop_spec bs off b1 i3 (by scalar_tac) hb (by simp [hb1]; scalar_tac) as ⟨r, hr⟩
    rw [hr, hb1, hi3]
    have hlt : off.val + i.val < bs.val.length := by scalar_tac
    rw [show 48 - i.val = (48 - (i.val + 1)) + 1 by scalar_tac, List.drop_eq_getElem_cons hlt,
      List.take_succ_cons, show off.val + (i.val + 1) = off.val + i.val + 1 by ring]
    simp [hx, hi1]
  · have : i.val = 48 := by scalar_tac
    simp [this]
termination_by 48 - i.val
decreasing_by scalar_decr_tac

/-- A compressed G1 point at `bs[off..off + 48]`. -/
theorem g1_at_spec (bs : Slice U8) (off : Usize) (hb : off.val + 48 ≤ bs.length) :
    verify.g1_at bs off ⦃ o => OptAff o (JamCrypto.G1.decompress (((sbytes bs).drop off.val).take 48)) ⦄ := by
  unfold verify.g1_at
  step with g1_at_loop_spec bs off (alloc.vec.Vec.new U8) 0#usize (by simp) hb (by simp; scalar_tac) as ⟨b, hb'⟩
  step with decompress_spec (alloc.vec.Vec.deref b) as ⟨o, ho⟩
  have e : sbytes (alloc.vec.Vec.deref b) = ((sbytes bs).drop off.val).take 48 := by
    simp [sbytes, Refines.JamBandersnatch.deref_val, hb', List.map_drop, List.map_take]
  rw [e] at ho; exact ho

/-- An optional field element. -/
def OptFr (o : Option fr.Fr) (v : Option Nat) : Prop :=
  match o, v with
  | none, none => True
  | some c, some x => FrRepr c x
  | _, _ => False

/-- An element of $\mathbb{F}_r$ at `bs[off..off + 32]` (jam-lean `decodeFr`). -/
theorem fr_at_spec (bs : Slice U8) (off : Usize) (hb : off.val + 32 ≤ bs.length) :
    verify.fr_at bs off ⦃ o => OptFr o (JamCrypto.Ring.decodeFr (((sbytes bs).drop off.val).take 32)) ⦄ := by
  unfold verify.fr_at
  step with fr_from_le_checked_spec bs off hb as ⟨o, ho⟩
  rw [decodeFr_eq]
  have hl : (((sbytes bs).drop off.val).take 32).length = 32 := by simp [Slice.length] at hb ⊢; omega
  have hv : JamCrypto.Field.ofLE (((sbytes bs).drop off.val).take 32) = leU8 ((bs.val.drop off.val).take 32) := by
    rw [← ofLE_map]; simp [sbytes, List.map_drop, List.map_take]
  rw [hv]
  by_cases hlt : leU8 ((bs.val.drop off.val).take 32) < JamCrypto.Bandersnatch.q
  · simp only [hlt, ite_true] at ho
    obtain ⟨c, rfl, hc⟩ := ho
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hl, Rq ▸ hlt⟩)]
    exact hc
  · simp only [hlt, ite_false] at ho
    subst ho
    rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hlt (Rq ▸ h.2)))]
    trivial

/-- The `k`-th evaluation of the 592-octet ring proof `bs`. -/
abbrev evalAt (bs : List UInt8) (k : Nat) : Option Nat :=
  JamCrypto.Ring.decodeFr ((bs.drop (192 + 32 * k)).take 32)

theorem dec_loop_false (bs : Slice U8) (evals : alloc.vec.Vec fr.Fr) (k : Usize) :
    verify.decode_ring_proof_loop bs evals false k ⦃ r => r.2 = false ⦄ := by
  unfold verify.decode_ring_proof_loop
  split <;> simp

theorem dec_loop_spec (bs : Slice U8) (hbs : bs.length = 592) (evals : alloc.vec.Vec fr.Fr) (k : Usize)
    (hk : k.val ≤ 7) (A : List Nat) (hA : FrVec evals.val A.toArray) (hel : evals.length + (7 - k.val) ≤ Usize.max) :
    verify.decode_ring_proof_loop bs evals true k ⦃ r =>
      match (List.range' k.val (7 - k.val)).mapM (evalAt (sbytes bs)) with
      | some E => r.2 = true ∧ FrVec r.1.val (A ++ E).toArray
      | none => r.2 = false ⦄ := by
  unfold verify.decode_ring_proof_loop
  split
  · rename_i hlt
    simp only [↓reduceIte]
    have hk7 : 7 - k.val = (7 - (k.val + 1)) + 1 := by scalar_tac
    rw [hk7, List.range'_succ, List.mapM_cons]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step with fr_at_spec bs i1 (by scalar_tac) as ⟨o, ho⟩
    have hf : (((sbytes bs).drop i1.val).take 32) = ((sbytes bs).drop (192 + 32 * k.val)).take 32 := by
      rw [hi1, hi]
    rw [hf] at ho
    change OptFr o (evalAt (sbytes bs) k.val) at ho
    generalize evalAt (sbytes bs) k.val = F at ho ⊢
    cases o with
    | none =>
      cases F with
      | none =>
        simp only
        step as ⟨k1, hk1⟩
        apply WP.spec_mono (dec_loop_false bs evals k1)
        intro r hr; simpa using hr
      | some _ => exact absurd ho id
    | some e =>
      cases F with
      | none => exact absurd ho id
      | some x =>
        simp only
        step as ⟨ev1, hev1⟩
        step as ⟨k1, hk1⟩
        have hA1 : FrVec ev1.val (A ++ [x]).toArray := by
          rw [hev1, show (A ++ [x]).toArray = A.toArray.push x by simp]; exact frVec_push hA ho
        step with dec_loop_spec bs hbs ev1 k1 (by scalar_tac) (A ++ [x]) hA1 (by simp [hev1]; scalar_tac) as ⟨r, hr⟩
        rw [hk1] at hr
        simp only [Option.bind_eq_bind, Option.bind_some]
        generalize (List.range' (k.val + 1) (7 - (k.val + 1))).mapM (evalAt (sbytes bs)) = M at hr ⊢
        cases M with
        | none => simpa using hr
        | some E => simpa [List.append_assoc] using hr
  · rename_i hge
    have : k.val = 7 := by scalar_tac
    simp only [this, Nat.sub_self, List.range'_zero, List.mapM_nil]
    simpa using hA
termination_by 7 - k.val
decreasing_by scalar_decr_tac

/-- The Rust ring proof represents jam-lean's. -/
def RPRepr (P : verify.RingProof) (p : JamCrypto.Ring.RingProof) : Prop :=
  AffRepr P.c_bits p.cBits ∧ AffRepr P.c_ipa p.cIpa ∧ AffRepr P.c_ax p.cAx ∧ AffRepr P.c_ay p.cAy ∧
  FrVec P.evals.val p.evals ∧ AffRepr P.c_quot p.cQuot ∧ FrRepr P.lin p.linAtZetaOmega ∧
  AffRepr P.p_zeta p.proofZeta ∧ AffRepr P.p_zeta_omega p.proofZetaOmega

def OptRP (o : Option verify.RingProof) (v : Option JamCrypto.Ring.RingProof) : Prop :=
  match o, v with
  | none, none => True
  | some P, some p => RPRepr P p
  | _, _ => False

/-- A relation between optional values: both `none`, or both `some` and related by `R`. -/
def OptRel {α β : Type} (R : α → β → Prop) : Option α → Option β → Prop
  | none, none => True
  | some a, some b => R a b
  | _, _ => False

theorem optAff_rel (o : Option jam_bls12381.g1.Aff) (w : Option JamCrypto.G1.Aff) : OptAff o w → OptRel AffRepr o w := by
  cases o <;> cases w <;> exact id

theorem optFr_rel (o : Option fr.Fr) (w : Option Nat) : OptFr o w → OptRel FrRepr o w := by
  cases o <;> cases w <;> exact id

theorem optRel_none {α β : Type} {R : α → β → Prop} {v : Option β} (h : OptRel R none v) : v = none := by
  cases v; rfl; exact absurd h id

theorem optRel_some {α β : Type} {R : α → β → Prop} {a : α} {v : Option β} (h : OptRel R (some a) v) :
    ∃ b, v = some b ∧ R a b := by
  cases v; exact absurd h id; exact ⟨_, rfl, h⟩

/-- Steps through a decoder returning an `Option` related to jam-lean's by `OptRel`: the `none`
    case returns `none` on both sides; the `some` case names the value `a`, jam-lean's `b`, and the
    relation `h`. -/
macro "ocase" spec:term " => " a:ident b:ident h:ident : tactic => `(tactic| (
  step with $spec as ⟨o, ho⟩
  rcases o with _ | $a:ident
  · rw [optRel_none ho, Option.bind_none]; exact ret_ok trivial
  obtain ⟨$b:ident, hv, $h:ident⟩ := optRel_some ho
  rw [hv, Option.bind_some]
  simp only))

theorem g1_at_spec' (bs : Slice U8) (off : Nat) (u : Usize) (hu : u.val = off) (hb : off + 48 ≤ bs.length) :
    verify.g1_at bs u ⦃ o => OptRel AffRepr o (JamCrypto.G1.decompress (((sbytes bs).drop off).take 48)) ⦄ := by
  subst hu; exact WP.spec_mono (g1_at_spec bs u hb) (fun o h => optAff_rel _ _ h)

theorem fr_at_spec' (bs : Slice U8) (off : Nat) (u : Usize) (hu : u.val = off) (hb : off + 32 ≤ bs.length) :
    verify.fr_at bs u ⦃ o => OptRel FrRepr o (JamCrypto.Ring.decodeFr (((sbytes bs).drop off).take 32)) ⦄ := by
  subst hu; exact WP.spec_mono (fr_at_spec bs u hb) (fun o h => optFr_rel _ _ h)

/-- Decoding of the 592-octet ring proof (jam-lean `decodeRingProof`). -/
theorem decode_ring_proof_spec (bs : Slice U8) :
    verify.decode_ring_proof bs ⦃ o => OptRP o (JamCrypto.Ring.decodeRingProof (sbytes bs)) ⦄ := by
  unfold verify.decode_ring_proof
  rw [decodeRingProof_eq]
  by_cases hl : bs.length = 592
  · have h1 : ¬ (Slice.len bs != 592#usize) = true := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not]
      apply UScalar.eq_of_val_eq; simp [hl]
    have h2 : (sbytes bs).length = 592 := by simp [hl]
    simp only [Bool.not_eq_true] at h1
    simp only [h1, Bool.false_eq_true, ↓reduceIte]
    rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
    ocase g1_at_spec' bs 0 0#usize rfl (by omega) => P0 p0 h0
    ocase g1_at_spec' bs 48 48#usize rfl (by omega) => P1 p1 h1
    ocase g1_at_spec' bs 96 96#usize rfl (by omega) => P2 p2 h2
    ocase g1_at_spec' bs 144 144#usize rfl (by omega) => P3 p3 h3
    step with dec_loop_spec bs hl (alloc.vec.Vec.new fr.Fr) 0#usize (by simp) [] (by simpa using frVec_nil)
      (by simp; scalar_tac) as ⟨ev, okv, hr⟩
    have e : (List.range 7).mapM (fun k => JamCrypto.Ring.decodeFr (((sbytes bs).drop (192 + 32 * k)).take 32)) =
        (List.range' 0 (7 - 0)).mapM (evalAt (sbytes bs)) := by
      rw [List.range_eq_range']
    rw [e]
    generalize (List.range' 0 (7 - 0)).mapM (evalAt (sbytes bs)) = M at hr ⊢
    cases M with
    | none =>
      simp only at hr
      simp only [hr, Bool.false_eq_true, ↓reduceIte, Option.bind_none]
      exact ret_ok trivial
    | some E =>
      simp only [List.nil_append] at hr
      obtain ⟨hok, hev⟩ := hr
      simp only [hok, ↓reduceIte, Option.bind_some]
      ocase g1_at_spec' bs 416 416#usize rfl (by omega) => P4 p4 h4
      ocase fr_at_spec' bs 464 464#usize rfl (by omega) => L l hL
      ocase g1_at_spec' bs 496 496#usize rfl (by omega) => P5 p5 h5
      ocase g1_at_spec' bs 544 544#usize rfl (by omega) => P6 p6 h6
      exact ret_ok ⟨h0, h1, h2, h3, hev, h4, hL, h5, h6⟩
  · have h1 : (Slice.len bs != 592#usize) = true := by
      rw [bne_iff_ne]; intro h; apply hl; have := congrArg UScalar.val h; simpa using this
    have h2 : ¬ (sbytes bs).length = 592 := by simpa using hl
    simp only [h1, ↓reduceIte]
    rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
    exact ret_ok trivial

/-! ## Octet encodings -/

theorem map_leDigits (l : List U8) :
    l.map (fun b => UInt8.ofNat b.val) = Spec.Bls12381.leDigits l.length (leU8 l) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hb : b.val < 256 := by scalar_tac
    simp only [List.map_cons, List.length_cons, Spec.Bls12381.leDigits, leU8, ih]
    congr 2
    · omega
    · omega

/-- The 32 little-endian octets of an element (jam-lean `frLE`). -/
theorem fr_to_le_frLE {a : fr.Fr} {x : Nat} (ha : FrRepr a x) :
    fr.to_le a ⦃ o => abytes o = JamCrypto.Ring.frLE x ⦄ := by
  apply WP.spec_mono (fr_to_le_spec ha)
  intro o ho
  rw [frLE_eq, Spec.Bls12381.toLE_eq, abytes, map_leDigits, ho]
  simp

theorem byteArr_toList (l : List U8) : (byteArr l).toList = l.map (fun b => UInt8.ofNat b.val) := by
  rw [Spec.toList_eq_data]; simp [byteArr]

theorem push_frs_loop_spec (v : alloc.vec.Vec U8) (xs : Slice fr.Fr) (A : Array Nat)
    (hA : FrVec xs.val A) (i : Usize) (hi : i.val ≤ xs.length)
    (hlen : v.length + 32 * (xs.length - i.val) ≤ Usize.max) :
    verify.push_frs_loop v xs i ⦃ r => bytes r = bytes v ++ ((A.toList.drop i.val).map JamCrypto.Ring.frLE).flatten ∧
      r.length = v.length + 32 * (xs.length - i.val) ⦄ := by
  unfold verify.push_frs_loop
  simp only
  split
  · rename_i hlt
    have hil : i.val < xs.val.length := by scalar_tac
    step as ⟨f, hf⟩
    have hfr : FrRepr f A[i.val]! := by rw [hf]; exact hA.2 i.val hil
    step with fr_to_le_frLE hfr as ⟨a, ha⟩
    step as ⟨s, hs⟩
    step with vpush_all_spec v s (by simp [hs]; scalar_tac) as ⟨v1, hv1⟩
    step as ⟨i2, hi2⟩
    step with push_frs_loop_spec v1 xs A hA i2 (by scalar_tac) (by simp [hv1, hs]; scalar_tac) as ⟨r, hr1, hr2⟩
    have hAl : i.val < A.toList.length := by rw [Array.length_toList, ← hA.1]; exact hil
    refine ⟨?_, ?_⟩
    · rw [hr1, hi2, List.drop_eq_getElem_cons hAl]
      simp only [List.map_cons, List.flatten_cons, ← List.append_assoc]
      have e : A.toList[i.val] = A[i.val]! := by
        rw [Array.getElem_toList]; simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hAl)]
      rw [e, ← ha]
      simp [bytes, abytes, hv1, hs]
    · rw [hr2, hi2]; simp [hv1, hs]; scalar_tac
  · have : i.val = xs.length := by scalar_tac
    simp only [WP.spec_ok]
    refine ⟨?_, by simp [this]⟩
    rw [List.drop_of_length_le (by rw [Array.length_toList, ← hA.1]; scalar_tac)]
    simp
termination_by xs.length - i.val
decreasing_by scalar_decr_tac

/-! ## The transcript's challenges -/

theorem l_vk : sbytes (Std.Array.to_slice verify.L_VK) = "vk".toUTF8.toList := by
  rw [labels_eq.1]; simp [sbytes, verify.L_VK, Std.Array.make]
theorem l_instance : sbytes (Std.Array.to_slice verify.L_INSTANCE) = "instance".toUTF8.toList := by
  rw [labels_eq.2.1]; simp [sbytes, verify.L_INSTANCE, Std.Array.make]
theorem l_committed : sbytes (Std.Array.to_slice verify.L_COMMITTED) = "committed_cols".toUTF8.toList := by
  rw [labels_eq.2.2.1]; simp [sbytes, verify.L_COMMITTED, Std.Array.make]
theorem l_agg : sbytes (Std.Array.to_slice verify.L_AGG) = "constraints_aggregation".toUTF8.toList := by
  rw [labels_eq.2.2.2.1]; simp [sbytes, verify.L_AGG, Std.Array.make]
theorem l_quot : sbytes (Std.Array.to_slice verify.L_QUOT) = "quotient".toUTF8.toList := by
  rw [labels_eq.2.2.2.2.1]; simp [sbytes, verify.L_QUOT, Std.Array.make]
theorem l_eval_point : sbytes (Std.Array.to_slice verify.L_EVAL_POINT) = "evaluation_point".toUTF8.toList := by
  rw [labels_eq.2.2.2.2.2.1]; simp [sbytes, verify.L_EVAL_POINT, Std.Array.make]
theorem l_reg_evals : sbytes (Std.Array.to_slice verify.L_REG_EVALS) = "register_evaluations".toUTF8.toList := by
  rw [labels_eq.2.2.2.2.2.2.1]; simp [sbytes, verify.L_REG_EVALS, Std.Array.make]
theorem l_shifted : sbytes (Std.Array.to_slice verify.L_SHIFTED) = "shifted_linearization_evaluation".toUTF8.toList := by
  rw [labels_eq.2.2.2.2.2.2.2.1]; simp [sbytes, verify.L_SHIFTED, Std.Array.make]
theorem l_kzg_agg : sbytes (Std.Array.to_slice verify.L_KZG_AGG) = "kzg_aggregation".toUTF8.toList := by
  rw [labels_eq.2.2.2.2.2.2.2.2.1]; simp [sbytes, verify.L_KZG_AGG, Std.Array.make]
theorem l_kzg_zeta : sbytes (Std.Array.to_slice verify.L_KZG_ZETA) = "kzg_proof_zeta".toUTF8.toList := by
  rw [labels_eq.2.2.2.2.2.2.2.2.2.1]; simp [sbytes, verify.L_KZG_ZETA, Std.Array.make]
theorem l_kzg_zeta_omega : sbytes (Std.Array.to_slice verify.L_KZG_ZETA_OMEGA) = "kzg_proof_zeta_omega".toUTF8.toList := by
  rw [labels_eq.2.2.2.2.2.2.2.2.2.2.1]; simp [sbytes, verify.L_KZG_ZETA_OMEGA, Std.Array.make]
theorem l_rng : sbytes (Std.Array.to_slice verify.L_RNG) = "transcript_rng".toUTF8.toList := by
  rw [labels_eq.2.2.2.2.2.2.2.2.2.2.2.1]; simp [sbytes, verify.L_RNG, Std.Array.make]
theorem suite_label : sbytes (Std.Array.to_slice verify.SUITE_LABEL) = JamCrypto.Ring.Consts.v081Vectors.label := by
  rw [labels_eq.2.2.2.2.2.2.2.2.2.2.2.2.2]; simp [sbytes, verify.SUITE_LABEL, Std.Array.make]

/-- `u64_le` reads 8 little-endian octets. -/
theorem u64_le_leU8 (bs : Slice U8) (off : Usize) (hb : off.val + 8 ≤ bs.length) :
    srs.u64_le bs off ⦃ r => r.val = leU8 ((bs.val.drop off.val).take 8) ⦄ := by
  unfold srs.u64_le
  exact u64_loop_spec bs off 0#u64 0#usize (by simp) hb (by simp [beU8])

theorem to_slice_sbytes {n : Usize} (x : Std.Array U8 n) : sbytes (Std.Array.to_slice x) = abytes x := by
  simp [sbytes, abytes]

theorem srs_g2_get {S : srs.Srs} {s : JamCrypto.Ring.Srs} (hS : SrsRepr S s) (i : Nat) (hi : i < S.g2.length) :
    (s.g2Raw[i]!).toList = abytes (S.g2.val[i]'hi) := by
  have h := hS.2.1
  have hl : i < s.g2Raw.size := by
    have := congrArg List.length h; simp at this; rw [this]; exact hi
  have e : s.g2Raw[i]! = byteArr (S.g2.val[i]'hi).val := by
    rw [getElem!_pos s.g2Raw i hl, ← Array.getElem_toList (h := hl)]
    simp only [h, List.getElem_map]
  rw [e, byteArr_toList]; rfl

theorem srs_g1_get {S : srs.Srs} {s : JamCrypto.Ring.Srs} (hS : SrsRepr S s) {g : JamCrypto.G1.Aff}
    (hg : s.g1[0]? = some g) : ∃ h : 0 < S.g1.length, AffRepr (S.g1.val[0]'h) g := by
  have h := hS.1
  have hl : 0 < s.g1.toList.length := by
    rw [Array.length_toList]; exact (Array.getElem?_eq_some_iff.mp hg).1
  have hlen := h.length_eq
  refine ⟨by simp [alloc.vec.Vec.length]; omega, ?_⟩
  have := h.get (by omega) hl
  have e : s.g1.toList[0] = g := by
    rw [Array.getElem_toList]; exact (Array.getElem?_eq_some_iff.mp hg).2
  simp only [List.get_eq_getElem, e] at this; exact this

set_option maxHeartbeats 2000000 in
theorem ring_challenges_spec {K : Type} {inst : jam_hash.Shake128 K} (hK : Shake128Refines inst.shake128)
    {S : srs.Srs} {s : JamCrypto.Ring.Srs} (hS : SrsRepr S s) (hg2 : 2 ≤ S.g2.length)
    {g : JamCrypto.G1.Aff} (hg : s.g1[0]? = some g) (lbl : Slice U8) (hlbl : lbl.length ≤ 64)
    {CX CY CSEL : jam_bls12381.g1.Aff} {cx cy csel : JamCrypto.G1.Aff} (hcx : AffRepr CX cx)
    (hcy : AffRepr CY cy) (hcsel : AffRepr CSEL csel) {R : curve.Aff} {r : JamCrypto.Ring.Curve.Aff}
    (hr : CAff R r) {P : verify.RingProof} {p : JamCrypto.Ring.RingProof} (hp : RPRepr P p)
    (hev : P.evals.length = 7) :
    verify.ring_challenges inst S lbl CX CY CSEL R P ⦃ c =>
      FrVec c.1.val (challengesOf s g (sbytes lbl) cx cy csel r p).1.toArray ∧
      FrRepr c.2.1 (challengesOf s g (sbytes lbl) cx cy csel r p).2.1 ∧
      FrVec c.2.2.1.val (challengesOf s g (sbytes lbl) cx cy csel r p).2.2.1.toArray ∧
      limbsVal c.2.2.2.val = (challengesOf s g (sbytes lbl) cx cy csel r p).2.2.2 ∧
      limbsVal c.2.2.2.val < 2 ^ 128 ⦄ := by
  obtain ⟨hp0, hp1, hp2, hp3, hpe, hp4, hpl, hp5, hp6⟩ := hp
  obtain ⟨h0, hg0⟩ := srs_g1_get hS hg
  unfold verify.ring_challenges
  step as ⟨a, ha⟩
  rw [ha] at *
  step with encode_uncompressed_spec hg0 as ⟨x0, hx0⟩
  step as ⟨s0, hs0⟩
  step with vpush_all_spec (alloc.vec.Vec.new U8) s0 (by simp [hs0]; scalar_tac) as ⟨vk, hvk⟩
  step as ⟨a2, ha2⟩
  step as ⟨s1, hs1⟩
  step with vpush_all_spec vk s1 (by simp [hvk, hs0, hs1]; scalar_tac) as ⟨vk1, hvk1⟩
  step as ⟨a3, ha3⟩
  step as ⟨s2, hs2⟩
  step with vpush_all_spec vk1 s2 (by simp [hvk1, hvk, hs0, hs1, hs2]; scalar_tac) as ⟨vk2, hvk2⟩
  step with encode_uncompressed_spec hcx as ⟨x3, hx3⟩
  step as ⟨s3, hs3⟩
  step with vpush_all_spec vk2 s3 (by simp [hvk2, hvk1, hvk, hs0, hs1, hs2, hs3]; scalar_tac) as ⟨vk3, hvk3⟩
  step with encode_uncompressed_spec hcy as ⟨x4, hx4⟩
  step as ⟨s4, hs4⟩
  step with vpush_all_spec vk3 s4 (by simp [hvk3, hvk2, hvk1, hvk, hs0, hs1, hs2, hs3, hs4]; scalar_tac) as ⟨vk4, hvk4⟩
  step with encode_uncompressed_spec hcsel as ⟨x5, hx5⟩
  step as ⟨s5, hs5⟩
  step with vpush_all_spec vk4 s5 (by simp [hvk4, hvk3, hvk2, hvk1, hvk, hs0, hs1, hs2, hs3, hs4, hs5]; scalar_tac) as ⟨vk5, hvk5⟩
  have hvkl : vk5.length = 768 := by
    simp [hvk5, hvk4, hvk3, hvk2, hvk1, hvk, hs0, hs1, hs2, hs3, hs4, hs5, alloc.vec.Vec.length]
  have hvkb : sbytes (alloc.vec.Vec.deref vk5) = JamCrypto.G1.encodeUncompressed g ++ (s.g2Raw[0]!).toList ++
      (s.g2Raw[1]!).toList ++ JamCrypto.G1.encodeUncompressed cx ++ JamCrypto.G1.encodeUncompressed cy ++
      JamCrypto.G1.encodeUncompressed csel := by
    rw [srs_g2_get hS 0 (by omega), srs_g2_get hS 1 (by omega), ← hx0, ← hx3, ← hx4, ← hx5]
    simp [sbytes, abytes, Refines.JamBandersnatch.deref_val, hvk5, hvk4, hvk3, hvk2, hvk1, hvk, hs0, hs1, hs2,
      hs3, hs4, hs5, ha2, ha3]
  have hd5 : (alloc.vec.Vec.deref vk5).length = 768 := by
    simp [Slice.length, Refines.JamBandersnatch.deref_val]; simpa [alloc.vec.Vec.length] using hvkl
  -- the transcript
  step with new_transcript_spec lbl (by scalar_tac) as ⟨t, ht, htl⟩
  step as ⟨s6, hs6⟩
  step with label_spec ht s6 (by simp [hs6]; scalar_tac) as ⟨t1, ht1, ht1l⟩
  rw [hs6, l_vk] at ht1
  simp only [hs6] at ht1l
  step with label_spec ht1 (alloc.vec.Vec.deref vk5) (by simp at ht1l; scalar_tac) as ⟨t2, ht2, ht2l⟩
  rw [hvkb] at ht2
  step as ⟨s8, hs8⟩
  step with label_spec ht2 s8 (by simp [hs8] at *; scalar_tac) as ⟨t3, ht3, ht3l⟩
  rw [hs8, l_instance] at ht3
  simp only [hs8] at ht3l
  step with fr_to_le_frLE hr.1 as ⟨a7, ha7⟩
  step as ⟨s9, hs9⟩
  step with vpush_all_spec (alloc.vec.Vec.new U8) s9 (by simp [hs9]; scalar_tac) as ⟨i0, hi0⟩
  step with fr_to_le_frLE hr.2 as ⟨a8, ha8⟩
  step as ⟨s10, hs10⟩
  step with vpush_all_spec i0 s10 (by simp [hs10, hi0, hs9]; scalar_tac) as ⟨i1, hi1⟩
  have hib : sbytes (alloc.vec.Vec.deref i1) = JamCrypto.Ring.frLE r.x ++ JamCrypto.Ring.frLE r.y := by
    rw [← ha7, ← ha8]; simp [sbytes, abytes, Refines.JamBandersnatch.deref_val, hi1, hi0, hs9, hs10]
  have hil : (alloc.vec.Vec.deref i1).length = 64 := by
    simp [Slice.length, Refines.JamBandersnatch.deref_val, hi1, hi0, hs9, hs10]
  step with label_spec ht3 (alloc.vec.Vec.deref i1) (by simp at ht3l ht2l ht1l; scalar_tac) as ⟨t4, ht4, ht4l⟩
  rw [hib] at ht4
  step as ⟨s12, hs12⟩
  step with label_spec ht4 s12 (by simp [hs12] at *; scalar_tac) as ⟨t5, ht5, ht5l⟩
  rw [hs12, l_committed] at ht5
  simp only [hs12] at ht5l
  step with encode_uncompressed_spec hp0 as ⟨x9, hx9⟩
  step as ⟨s13, hs13⟩
  step with vpush_all_spec (alloc.vec.Vec.new U8) s13 (by simp [hs13]; scalar_tac) as ⟨c0, hc0⟩
  step with encode_uncompressed_spec hp1 as ⟨x10, hx10⟩
  step as ⟨s14, hs14⟩
  step with vpush_all_spec c0 s14 (by simp [hs14, hc0, hs13]; scalar_tac) as ⟨c1, hc1⟩
  step with encode_uncompressed_spec hp2 as ⟨x11, hx11⟩
  step as ⟨s15, hs15⟩
  step with vpush_all_spec c1 s15 (by simp [hs15, hc1, hc0, hs14, hs13]; scalar_tac) as ⟨c2, hc2⟩
  step with encode_uncompressed_spec hp3 as ⟨x12, hx12⟩
  step as ⟨s16, hs16⟩
  step with vpush_all_spec c2 s16 (by simp [hs16, hc2, hs15, hc1, hc0, hs14, hs13]; scalar_tac) as ⟨c3, hc3⟩
  have hcb : sbytes (alloc.vec.Vec.deref c3) = JamCrypto.G1.encodeUncompressed p.cBits ++
      JamCrypto.G1.encodeUncompressed p.cIpa ++ JamCrypto.G1.encodeUncompressed p.cAx ++
      JamCrypto.G1.encodeUncompressed p.cAy := by
    rw [← hx9, ← hx10, ← hx11, ← hx12]
    simp [sbytes, abytes, Refines.JamBandersnatch.deref_val, hc3, hc2, hc1, hc0, hs13, hs14, hs15, hs16]
  have hcl : (alloc.vec.Vec.deref c3).length = 384 := by
    simp [Slice.length, Refines.JamBandersnatch.deref_val, hc3, hc2, hc1, hc0, hs13, hs14, hs15, hs16]
  step with label_spec ht5 (alloc.vec.Vec.deref c3) (by simp at *; scalar_tac) as ⟨t6, ht6, ht6l⟩
  rw [hcb] at ht6
  step as ⟨s18, hs18⟩
  step with fr_challenges_spec hK ht6 s18 "constraints_aggregation" (by rw [hs18, l_agg]) 7#usize (by simp)
    (by simp [hs18] at *; scalar_tac) as ⟨alphas, t7, hal, ht7, ht7l⟩
  step as ⟨s19, hs19⟩
  step with label_spec ht7 s19 (by simp [hs19] at *; scalar_tac) as ⟨t8, ht8, ht8l⟩
  rw [hs19, l_quot] at ht8
  simp only [hs19] at ht8l
  step with encode_uncompressed_spec hp4 as ⟨x13, hx13⟩
  step as ⟨s20, hs20⟩
  step with label_spec ht8 s20 (by simp [hs20] at *; scalar_tac) as ⟨t9, ht9, ht9l⟩
  rw [hs20, to_slice_sbytes, hx13] at ht9
  simp only [hs20] at ht9l
  step as ⟨s21, hs21⟩
  step with fr_challenge_spec hK ht9 s21 "evaluation_point" (by rw [hs21, l_eval_point])
    (by simp [hs21] at *; scalar_tac) as ⟨zeta, t10, hz, ht10, ht10l⟩
  step as ⟨s22, hs22⟩
  step with label_spec ht10 s22 (by simp [hs22] at *; scalar_tac) as ⟨t11, ht11, ht11l⟩
  rw [hs22, l_reg_evals] at ht11
  simp only [hs22] at ht11l
  step with push_frs_loop_spec (alloc.vec.Vec.new U8) (alloc.vec.Vec.deref P.evals) p.evals
    (by simpa [alloc.vec.Vec.deref] using hpe) 0#usize (by simp) (by simp [Slice.length, alloc.vec.Vec.deref]; scalar_tac)
    as ⟨ev, hev1, hev2⟩
  have hevb : sbytes (alloc.vec.Vec.deref ev) = (p.evals.toList.map JamCrypto.Ring.frLE).flatten := by
    simpa [bytes, sbytes, Refines.JamBandersnatch.deref_val] using hev1
  have hevl : (alloc.vec.Vec.deref ev).length = 224 := by
    simp [Slice.length, Refines.JamBandersnatch.deref_val]
    simpa [Slice.length, Refines.JamBandersnatch.deref_val, alloc.vec.Vec.deref, hev, alloc.vec.Vec.length] using hev2
  step with label_spec ht11 (alloc.vec.Vec.deref ev) (by simp at *; scalar_tac) as ⟨t12, ht12, ht12l⟩
  rw [hevb] at ht12
  step as ⟨s25, hs25⟩
  step with label_spec ht12 s25 (by simp [hs25] at *; scalar_tac) as ⟨t13, ht13, ht13l⟩
  rw [hs25, l_shifted] at ht13
  simp only [hs25] at ht13l
  step with fr_to_le_frLE hpl as ⟨a14, ha14⟩
  step as ⟨s26, hs26⟩
  step with label_spec ht13 s26 (by simp [hs26] at *; scalar_tac) as ⟨t14, ht14, ht14l⟩
  rw [hs26, to_slice_sbytes, ha14] at ht14
  simp only [hs26] at ht14l
  step as ⟨s27, hs27⟩
  step with fr_challenges_spec hK ht14 s27 "kzg_aggregation" (by rw [hs27, l_kzg_agg]) 8#usize (by simp)
    (by simp [hs27] at *; scalar_tac) as ⟨nus, t15, hnu, ht15, ht15l⟩
  step as ⟨s28, hs28⟩
  step with label_spec ht15 s28 (by simp [hs28] at *; scalar_tac) as ⟨t16, ht16, ht16l⟩
  rw [hs28, l_kzg_zeta] at ht16
  simp only [hs28] at ht16l
  step with encode_uncompressed_spec hp5 as ⟨x15, hx15⟩
  step as ⟨s29, hs29⟩
  step with label_spec ht16 s29 (by simp [hs29] at *; scalar_tac) as ⟨t17, ht17, ht17l⟩
  rw [hs29, to_slice_sbytes, hx15] at ht17
  simp only [hs29] at ht17l
  step as ⟨s30, hs30⟩
  step with label_spec ht17 s30 (by simp [hs30] at *; scalar_tac) as ⟨t18, ht18, ht18l⟩
  rw [hs30, l_kzg_zeta_omega] at ht18
  simp only [hs30] at ht18l
  step with encode_uncompressed_spec hp6 as ⟨x16, hx16⟩
  step as ⟨s31, hs31⟩
  step with label_spec ht18 s31 (by simp [hs31] at *; scalar_tac) as ⟨t19, ht19, ht19l⟩
  rw [hs31, to_slice_sbytes, hx16] at ht19
  simp only [hs31] at ht19l
  step as ⟨s32, hs32⟩
  step with challenge_spec hK ht19 s32 16#usize (by simp [hs32] at *; scalar_tac) as ⟨rbs, t20, hrb, _, _⟩
  rw [hs32, l_rng] at hrb
  have hrbl : rbs.val.length = 16 := by
    have := congrArg List.length hrb
    simp only [bytes, List.length_map, challenge_eq, shake128_length] at this; exact this
  step with u64_le_leU8 (alloc.vec.Vec.deref rbs) 0#usize
    (by simp [Slice.length, Refines.JamBandersnatch.deref_val, hrbl]) as ⟨lo, hlo⟩
  step with u64_le_leU8 (alloc.vec.Vec.deref rbs) 8#usize
    (by simp [Slice.length, Refines.JamBandersnatch.deref_val, hrbl]) as ⟨hi, hhi⟩
  simp only [challengesOf, append_eq]
  refine ⟨by simpa using hal, hz, by simpa using hnu, ?_, ?_⟩
  swap
  · have h1 : lo.val < 2 ^ 64 := by scalar_tac
    have h2 : hi.val < 2 ^ 64 := by scalar_tac
    simp [limbsVal, Std.Array.make]; omega
  rw [← hrb, bytes, ofLE_map]
  simp only [Refines.JamBandersnatch.deref_val, List.drop_zero] at hlo hhi
  have hsplit : rbs.val = (rbs.val.take 8) ++ ((rbs.val.drop 8).take 8) := by
    conv => lhs; rw [← List.take_append_drop 8 rbs.val]
    rw [List.take_of_length_le (l := rbs.val.drop 8) (by simp [hrbl])]
  rw [hsplit, leU8_append, ← hlo, ← hhi]
  simp [limbsVal, hrbl]

/-! ## The verifier's arithmetic -/

theorem domain_at_spec (dom : Usize) (hd : 0 < dom.val) {Z : fr.Fr} {z : Nat} (hz : FrRepr Z z) :
    verify.domain_at dom Z ⦃ r =>
      FrRepr r.1 (domainAt dom.val z).1 ∧ FrRepr r.2.1 (domainAt dom.val z).2.1 ∧
      FrRepr r.2.2.1 (domainAt dom.val z).2.2.1 ∧ FrRepr r.2.2.2.1 (domainAt dom.val z).2.2.2.1 ∧
      FrRepr r.2.2.2.2 (domainAt dom.val z).2.2.2.2 ⦄ := by
  unfold verify.domain_at
  step with fr_one_spec as ⟨one, hone⟩
  step with omega_spec dom hd as ⟨om, hom⟩
  step with rinv hom as ⟨oi, hoi⟩
  step as ⟨i, hi⟩
  have hiv : i.val = dom.val := by rw [hi, Refines.JamBandersnatch.cast_u64_usize]
  step with pow_u64_spec hz i as ⟨f, hf⟩
  step with rsub hf hone as ⟨zn1, hzn1⟩
  step with rsub hz hoi as ⟨f1, hf1⟩
  step with pow_u64_spec hoi 2#u64 as ⟨f2, hf2⟩
  step with rsub hz hf2 as ⟨f3, hf3⟩
  step with rmul hf1 hf3 as ⟨f4, hf4⟩
  step with pow_u64_spec hoi 3#u64 as ⟨f5, hf5⟩
  step with rsub hz hf5 as ⟨f6, hf6⟩
  step with rmul hf4 hf6 as ⟨prod, hprod⟩
  step with pow_u64_spec hoi 4#u64 as ⟨f7, hf7⟩
  step with rsub hz hf7 as ⟨nl, hnl⟩
  step with rinv hzn1 as ⟨f8, hf8⟩
  step with rmul hprod hf8 as ⟨vi, hvi⟩
  step with of_usize_spec dom as ⟨f9, hf9⟩
  step with rinv hf9 as ⟨f10, hf10⟩
  step with rmul hzn1 hf10 as ⟨zn, hzn⟩
  step with rsub hz hone as ⟨f11, hf11⟩
  step with rinv hf11 as ⟨f12, hf12⟩
  step with rmul hzn hf12 as ⟨lf, hlf⟩
  step with pow_u64_spec hom 4#u64 as ⟨f13, hf13⟩
  step with rmul hf13 hz as ⟨f14, hf14⟩
  step with rsub hf14 hone as ⟨f15, hf15⟩
  step with rinv hf15 as ⟨f16, hf16⟩
  step with rmul hzn hf16 as ⟨ll, hll⟩
  simp only [hiv] at hzn1 hvi hzn hlf hll
  exact ⟨hom, hnl, hvi, hlf, hll⟩

theorem dot_loop_spec (a b : Slice fr.Fr) (A B : Array Nat) (hA : FrVec a.val A) (hB : FrVec b.val B)
    (n : Usize) (hn : n.val = min a.length b.length) (acc : fr.Fr) (i : Usize) (hi : i.val ≤ n.val)
    (X : Nat) (hX : FrRepr acc X) :
    verify.dot_loop a b n acc i ⦃ r =>
      FrRepr r (((A.toList.zip B.toList).drop i.val).foldl (fun acc (x, c) => JamCrypto.Fr.add acc (JamCrypto.Fr.mul x c)) X) ⦄ := by
  unfold verify.dot_loop
  split
  · rename_i hlt
    have hia : i.val < a.val.length := by simp [Slice.length] at hn; scalar_tac
    have hib : i.val < b.val.length := by simp [Slice.length] at hn; scalar_tac
    step as ⟨f, hf⟩
    step as ⟨f1, hf1⟩
    have hfa : FrRepr f A[i.val]! := by rw [hf]; exact hA.2 i.val hia
    have hfb : FrRepr f1 B[i.val]! := by rw [hf1]; exact hB.2 i.val hib
    step with rmul hfa hfb as ⟨f2, hf2⟩
    step with radd hX hf2 as ⟨acc1, hacc1⟩
    step as ⟨i1, hi1⟩
    step with dot_loop_spec a b A B hA hB n hn acc1 i1 (by scalar_tac) _ hacc1 as ⟨r, hr⟩
    rw [hi1] at hr
    have hz : i.val < (A.toList.zip B.toList).length := by
      simp only [List.length_zip, Array.length_toList, ← hA.1, ← hB.1]; exact Nat.lt_min.mpr ⟨hia, hib⟩
    rw [List.drop_eq_getElem_cons hz, List.foldl_cons]
    have e : (A.toList.zip B.toList)[i.val] = (A[i.val]!, B[i.val]!) := by
      simp only [List.getElem_zip, Array.getElem_toList]
      have ha' : i.val < A.size := by rw [← hA.1]; exact hia
      have hb' : i.val < B.size := by rw [← hB.1]; exact hib
      simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ha',
        Array.getElem?_eq_getElem hb']
    rw [e]; exact hr
  · rename_i hge
    have hz : (A.toList.zip B.toList).length ≤ i.val := by
      simp only [List.length_zip, Array.length_toList, ← hA.1, ← hB.1]
      simp [Slice.length] at hn; scalar_tac
    rw [List.drop_of_length_le hz]
    exact ret_ok hX
termination_by n.val - i.val
decreasing_by scalar_decr_tac

/-- $\sum_i a_i b_i$ (`Spec.RingVerify.dot`). -/
theorem dot_spec (a b : Slice fr.Fr) (A B : Array Nat) (hA : FrVec a.val A) (hB : FrVec b.val B) :
    verify.dot a b ⦃ r => FrRepr r (dot A.toList B.toList) ⦄ := by
  unfold verify.dot
  simp only
  split
  · step with fr_zero_spec as ⟨z, hz⟩
    step with dot_loop_spec a b A B hA hB (Slice.len a) (by simp [Slice.length]; scalar_tac) z 0#usize
      (by simp) 0 hz as ⟨r, hr⟩
    simpa [dot] using hr
  · step with fr_zero_spec as ⟨z, hz⟩
    step with dot_loop_spec a b A B hA hB (Slice.len b) (by simp [Slice.length]; scalar_tac) z 0#usize
      (by simp) 0 hz as ⟨r, hr⟩
    simpa [dot] using hr

end Refines.JamRing
