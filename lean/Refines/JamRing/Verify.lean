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

end Refines.JamRing
