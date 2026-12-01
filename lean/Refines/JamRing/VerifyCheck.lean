import Refines.JamRing.Verify
import Refines.JamHash.Sha512
import Refines.JamHash.Shake

/-! # Ring VRF verification, part 2: the constraints, the commitments, the KZG check, and
**`verify081_spec`** (`crates/jam-ring/src/verify.rs` against jam-lean's `Ring.verify081`). -/

open Aeneas Aeneas.Std Result

namespace Refines.JamRing

open jam_ring jam_crypto_field Refines.JamCryptoField Refines.JamBls12381 Spec.RingVerify Bridge
open Refines.JamBandersnatch (ret_ok)

theorem combine_loop_spec (pts : Slice jam_bls12381.g1.Aff) (ks : Slice fr.Fr) (PL : List JamCrypto.G1.Aff)
    (hP : List.Forall₂ AffRepr pts.val PL) (K : Array Nat) (hK : FrVec ks.val K)
    (n : Usize) (hn : n.val = min pts.length ks.length) (acc : jam_bls12381.g1.Jac) (i : Usize)
    (hi : i.val ≤ n.val) (J : JamCrypto.G1.Jac) (hJ : JacRepr acc J) :
    verify.combine_loop pts ks n acc i ⦃ r =>
      JacRepr r (((PL.zip K.toList).drop i.val).foldl
        (fun acc (p, k) => JamCrypto.G1.addJ acc (JamCrypto.G1.smul p.toJac k)) J) ⦄ := by
  unfold verify.combine_loop
  split
  · rename_i hlt
    have hia : i.val < pts.val.length := by simp [Slice.length] at hn; scalar_tac
    have hik : i.val < ks.val.length := by simp [Slice.length] at hn; scalar_tac
    have hpl : i.val < PL.length := by rw [← hP.length_eq]; exact hia
    step as ⟨a, ha⟩
    have har : AffRepr a PL[i.val] := by rw [ha]; exact hP.get hia hpl
    step with aff_to_jac_spec har as ⟨j, hj⟩
    step as ⟨f, hf⟩
    have hfr : FrRepr f K[i.val]! := by rw [hf]; exact hK.2 i.val hik
    step with fr_to_int_spec hfr as ⟨k, hk⟩
    step with smul_spec hj k (by simp) (by simp; scalar_tac) as ⟨j1, hj1⟩
    step with add_j_spec hJ hj1 as ⟨acc1, hacc1⟩
    step as ⟨i1, hi1⟩
    step with combine_loop_spec pts ks PL hP K hK n hn acc1 i1 (by scalar_tac) _ hacc1 as ⟨r, hr⟩
    rw [hi1] at hr
    have hz : i.val < (PL.zip K.toList).length := by
      simp only [List.length_zip, Array.length_toList, ← hK.1]; exact Nat.lt_min.mpr ⟨hpl, hik⟩
    rw [List.drop_eq_getElem_cons hz, List.foldl_cons]
    have e : (PL.zip K.toList)[i.val] = (PL[i.val], K[i.val]!) := by
      simp only [List.getElem_zip, Array.getElem_toList]
      have hk' : i.val < K.size := by rw [← hK.1]; exact hik
      simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk']
    rw [e, ← hk]; exact hr
  · rename_i hge
    have hz : (PL.zip K.toList).length ≤ i.val := by
      simp only [List.length_zip, Array.length_toList, ← hK.1, ← hP.length_eq]
      simp [Slice.length] at hn; scalar_tac
    rw [List.drop_of_length_le hz]
    exact ret_ok hJ
termination_by n.val - i.val
decreasing_by scalar_decr_tac

/-- $\sum_i k_i \cdot P_i$ (jam-lean `Ring.combine`). -/
theorem combine_spec (pts : Slice jam_bls12381.g1.Aff) (ks : Slice fr.Fr) (PL : List JamCrypto.G1.Aff)
    (hP : List.Forall₂ AffRepr pts.val PL) (K : Array Nat) (hK : FrVec ks.val K) :
    verify.combine pts ks ⦃ r => JacRepr r (JamCrypto.Ring.combine PL K.toList) ⦄ := by
  unfold verify.combine
  simp only
  rw [combine_eq]
  split
  · step with jac_zero_spec as ⟨z, hz⟩
    step with combine_loop_spec pts ks PL hP K hK (Slice.len pts) (by simp [Slice.length]; scalar_tac) z 0#usize
      (by simp) _ hz as ⟨r, hr⟩
    simpa using hr
  · step with jac_zero_spec as ⟨z, hz⟩
    step with combine_loop_spec pts ks PL hP K hK (Slice.len ks) (by simp [Slice.length]; scalar_tac) z 0#usize
      (by simp) _ hz as ⟨r, hr⟩
    simpa using hr

theorem frVec_list {l : List fr.Fr} {xs : List Nat} (h : List.Forall₂ FrRepr l xs) : FrVec l xs.toArray := by
  refine ⟨by simp [h.length_eq], fun i hi => ?_⟩
  have hi' : i < xs.length := by rw [← h.length_eq]; exact hi
  have := h.get hi hi'
  simpa [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, hi'] using this

theorem into_vec_val {α : Type} {n : Usize} (a : Std.Array α n) :
    (alloc.slice.Slice.into_vec (Std.Array.to_slice a)).val = a.val := by
  simp [alloc.slice.Slice.into_vec, Std.Array.to_slice, alloc.vec.Vec.val, Slice.from_val]

theorem frVec_idx {e : Slice fr.Fr} {E : Array Nat} (hE : FrVec e.val E) (i : Nat) (hi : i < e.length) :
    FrRepr (e.val[i]'(by simpa [Slice.length] using hi)) E[i]! := hE.2 i (by simpa [Slice.length] using hi)

theorem constraints_at_spec {SD RS : curve.Aff} {sd rs : JamCrypto.Ring.Curve.Aff} (hsd : CAff SD sd)
    (hrs : CAff RS rs) (e : Slice fr.Fr) (E : Array Nat) (hE : FrVec e.val E) (h7 : e.length = 7)
    {NL LF LL : fr.Fr} {nl lf ll : Nat} (hnl : FrRepr NL nl) (hlf : FrRepr LF lf) (hll : FrRepr LL ll) :
    verify.constraints_at SD RS e NL LF LL ⦃ r => FrVec r.val (constraintsAt sd rs E nl lf ll).toArray ⦄ := by
  unfold verify.constraints_at
  step with fr_one_spec as ⟨one, hone⟩
  step as ⟨px, hpx⟩
  step as ⟨py, hpy⟩
  step as ⟨sel, hsel⟩
  step as ⟨b, hb⟩
  step as ⟨ipa, hipa⟩
  step as ⟨ax, hax⟩
  step as ⟨ay, hay⟩
  have rpx : FrRepr px E[0]! := by rw [hpx]; exact frVec_idx hE 0 (by omega)
  have rpy : FrRepr py E[1]! := by rw [hpy]; exact frVec_idx hE 1 (by omega)
  have rsel : FrRepr sel E[2]! := by rw [hsel]; exact frVec_idx hE 2 (by omega)
  have rb : FrRepr b E[3]! := by rw [hb]; exact frVec_idx hE 3 (by omega)
  have ripa : FrRepr ipa E[4]! := by rw [hipa]; exact frVec_idx hE 4 (by omega)
  have rax : FrRepr ax E[5]! := by rw [hax]; exact frVec_idx hE 5 (by omega)
  have ray : FrRepr ay E[6]! := by rw [hay]; exact frVec_idx hE 6 (by omega)
  step with to_ext_spec hsd as ⟨e1, he1⟩
  step with to_ext_spec hrs as ⟨e2, he2⟩
  step with add_e_spec he1 he2 as ⟨e3, he3⟩
  step with to_aff_spec he3 as ⟨sr, hsr⟩
  step with rsub hone rb as ⟨nb, hnb⟩
  step with rmul rax ray as ⟨axay, haxay⟩
  step with rmul rpx rpy as ⟨pxpy, hpxpy⟩
  step with rneg ripa as ⟨f, hf⟩
  step with rmul rsel rb as ⟨f1, hf1⟩
  step with rsub hf hf1 as ⟨f2, hf2⟩
  step with rmul hf2 hnl as ⟨c0, hc0⟩
  step with radd haxay hpxpy as ⟨f3, hf3⟩
  step with rmul rb hf3 as ⟨f4, hf4⟩
  step with rneg hf4 as ⟨f5, hf5⟩
  step with rmul hnb rax as ⟨f6, hf6⟩
  step with rsub hf5 hf6 as ⟨f7, hf7⟩
  step with rmul hf7 hnl as ⟨c1, hc1⟩
  step with rsub haxay hpxpy as ⟨f8, hf8⟩
  step with rmul rb hf8 as ⟨f9, hf9⟩
  step with rneg hf9 as ⟨f10, hf10⟩
  step with rmul hnb ray as ⟨f11, hf11⟩
  step with rsub hf10 hf11 as ⟨f12, hf12⟩
  step with rmul hf12 hnl as ⟨c2, hc2⟩
  step with rmul rb hnb as ⟨c3, hc3⟩
  step with rsub rax hsd.1 as ⟨f13, hf13⟩
  step with rmul hf13 hlf as ⟨f14, hf14⟩
  step with rsub rax hsr.1 as ⟨f15, hf15⟩
  step with rmul hf15 hll as ⟨f16, hf16⟩
  step with radd hf14 hf16 as ⟨c4, hc4⟩
  step with rsub ray hsd.2 as ⟨f17, hf17⟩
  step with rmul hf17 hlf as ⟨f18, hf18⟩
  step with rsub ray hsr.2 as ⟨f19, hf19⟩
  step with rmul hf19 hll as ⟨f20, hf20⟩
  step with radd hf18 hf20 as ⟨c5, hc5⟩
  step with rmul ripa hlf as ⟨f21, hf21⟩
  step with rsub ripa hone as ⟨f22, hf22⟩
  step with rmul hf22 hll as ⟨f23, hf23⟩
  step with radd hf21 hf23 as ⟨c6, hc6⟩
  step as ⟨y, hy⟩
  rw [hy, into_vec_val]
  apply frVec_list
  simp only [Std.Array.make]
  exact .cons hc0 (.cons hc1 (.cons hc2 (.cons hc3 (.cons hc4 (.cons hc5 (.cons hc6 .nil))))))

theorem lin_scalars_spec (al : Slice fr.Fr) (AL : List Nat) (hA : FrVec al.val AL.toArray) (h3 : 3 ≤ al.length)
    (e : Slice fr.Fr) (E : Array Nat) (hE : FrVec e.val E) (h7 : e.length = 7)
    {NL : fr.Fr} {nl : Nat} (hnl : FrRepr NL nl) :
    verify.lin_scalars al e NL ⦃ r => FrVec r.val (linScalars AL E nl).toArray ⦄ := by
  unfold verify.lin_scalars
  step as ⟨px, hpx⟩
  step as ⟨py, hpy⟩
  step as ⟨b, hb⟩
  step as ⟨ax, hax⟩
  step as ⟨ay, hay⟩
  have rpx : FrRepr px E[0]! := by rw [hpx]; exact frVec_idx hE 0 (by omega)
  have rpy : FrRepr py E[1]! := by rw [hpy]; exact frVec_idx hE 1 (by omega)
  have rb : FrRepr b E[3]! := by rw [hb]; exact frVec_idx hE 3 (by omega)
  have rax : FrRepr ax E[5]! := by rw [hax]; exact frVec_idx hE 5 (by omega)
  have ray : FrRepr ay E[6]! := by rw [hay]; exact frVec_idx hE 6 (by omega)
  step with fr_one_spec as ⟨one, hone⟩
  step with rsub hone rb as ⟨nb, hnb⟩
  step with rmul ray rpy as ⟨f1, hf1⟩
  step with a_spec as ⟨f2, hf2⟩
  step with rmul rax rpx as ⟨f3, hf3⟩
  step with rmul hf2 hf3 as ⟨f4, hf4⟩
  step with radd hf1 hf4 as ⟨f5, hf5⟩
  step with rmul rb hf5 as ⟨f6, hf6⟩
  step with radd hf6 hnb as ⟨f7, hf7⟩
  step with rmul hf7 hnl as ⟨cx1, hcx1⟩
  step with rmul rax rpy as ⟨f8, hf8⟩
  step with rmul rpx ray as ⟨f9, hf9⟩
  step with rsub hf8 hf9 as ⟨f10, hf10⟩
  step with rmul rb hf10 as ⟨f11, hf11⟩
  step with radd hf11 hnb as ⟨f12, hf12⟩
  step with rmul hf12 hnl as ⟨cy2, hcy2⟩
  step as ⟨g0, hg0⟩
  have r0 : FrRepr g0 AL.toArray[0]! := by rw [hg0]; exact frVec_idx hA 0 (by omega)
  step with rmul r0 hnl as ⟨f14, hf14⟩
  step as ⟨g1, hg1⟩
  have r1 : FrRepr g1 AL.toArray[1]! := by rw [hg1]; exact frVec_idx hA 1 (by omega)
  step with rmul r1 hcx1 as ⟨f16, hf16⟩
  step as ⟨g2, hg2⟩
  have r2 : FrRepr g2 AL.toArray[2]! := by rw [hg2]; exact frVec_idx hA 2 (by omega)
  step with rmul r2 hcy2 as ⟨f18, hf18⟩
  step as ⟨y, hy⟩
  rw [hy, into_vec_val]
  apply frVec_list
  simp only [Std.Array.make]
  exact .cons hf14 (.cons hf16 (.cons hf18 .nil))

theorem kzg_ok_spec {G : jam_bls12381.g1.Aff} {g : JamCrypto.G1.Aff} (hg : AffRepr G g)
    {Q Q1 : jam_bls12381.pairing.G2} {q q1 : JamCrypto.Pairing.G2} (hq : G2Repr Q q) (hq1 : G2Repr Q1 q1)
    {CL LIN : jam_bls12381.g1.Jac} {cl lin : JamCrypto.G1.Jac} (hcl : JacRepr CL cl) (hlin : JacRepr LIN lin)
    {P : verify.RingProof} {p : JamCrypto.Ring.RingProof} (hp : RPRepr P p)
    {Z ZO AY : fr.Fr} {z zo ay : Nat} (hz : FrRepr Z z) (hzo : FrRepr ZO zo) (hay : FrRepr AY ay)
    (rnd : Std.Array U64 4#usize) (hr : limbsVal rnd.val < JamCrypto.Bandersnatch.q) :
    verify.kzg_ok G Q Q1 CL LIN P Z ZO AY rnd ⦃ b => b = kzgOk g q q1 cl lin p z zo ay (limbsVal rnd.val) ⦄ := by
  obtain ⟨_, _, _, _, _, _, hpl, hp5, hp6⟩ := hp
  unfold verify.kzg_ok
  step with fr_from_int_spec rnd hr as ⟨rf, hrf⟩
  step with aff_to_jac_spec hp5 as ⟨pz, hpz⟩
  step with aff_to_jac_spec hp6 as ⟨pzo, hpzo⟩
  step with aff_to_jac_spec hg as ⟨j, hj⟩
  step with rmul hrf hpl as ⟨f, hf⟩
  step with radd hay hf as ⟨f1, hf1⟩
  step with fr_to_int_spec hf1 as ⟨a, ha⟩
  step with smul_spec hj a (by simp) (by simp; scalar_tac) as ⟨j1, hj1⟩
  step with fr_to_int_spec hz as ⟨a1, ha1⟩
  step with smul_spec hpz a1 (by simp) (by simp; scalar_tac) as ⟨j2, hj2⟩
  step with add_j_spec hj2 hcl as ⟨j3, hj3⟩
  step with fr_to_int_spec hzo as ⟨a2, ha2⟩
  step with smul_spec hpzo a2 (by simp) (by simp; scalar_tac) as ⟨j4, hj4⟩
  step with add_j_spec hj4 hlin as ⟨j5, hj5⟩
  step with smul_spec hj5 rnd (by simp) (by simp; scalar_tac) as ⟨j6, hj6⟩
  step with add_j_spec hj3 hj6 as ⟨j7, hj7⟩
  step with neg_j_spec hj7 as ⟨j8, hj8⟩
  step with add_j_spec hj1 hj8 as ⟨accA, haccA⟩
  step with smul_spec hpzo rnd (by simp) (by simp; scalar_tac) as ⟨j9, hj9⟩
  step with add_j_spec hpz hj9 as ⟨accP, haccP⟩
  step with Refines.JamBls12381.to_aff_spec haccA as ⟨a3, ha3⟩
  step with Refines.JamBls12381.to_aff_spec haccP as ⟨a4, ha4⟩
  step as ⟨y, hy⟩
  rw [ha, ha1, ha2] at *
  unfold kzgOk
  dsimp only
  apply pairing_check_spec
  rw [hy]
  simp only [alloc.vec.Vec.deref, into_vec_val, Std.Array.make]
  exact .cons ⟨ha3, hq⟩ (.cons ⟨ha4, hq1⟩ .nil)

theorem copy_frs_loop_spec (v ys : alloc.vec.Vec fr.Fr) (i : Usize) (hi : i.val ≤ v.length)
    (hl : ys.length + (v.length - i.val) ≤ Usize.max) :
    verify.ring_proof_ok_loop v ys i ⦃ r => r.val = ys.val ++ v.val.drop i.val ⦄ := by
  unfold verify.ring_proof_ok_loop
  simp only
  split
  · step as ⟨f, hf⟩
    step as ⟨ys1, hys1⟩
    step as ⟨i2, hi2⟩
    step with copy_frs_loop_spec v ys1 i2 (by scalar_tac) (by simp [hys1]; scalar_tac) as ⟨r, hr⟩
    rw [hr, hys1, hi2, List.drop_eq_getElem_cons (show i.val < v.val.length by scalar_tac)]
    simp [hf]
  · have : v.val.length ≤ i.val := by scalar_tac
    simp [List.drop_of_length_le this]
termination_by v.length - i.val
decreasing_by scalar_decr_tac

theorem srs_g2_some {S : srs.Srs} {s : JamCrypto.Ring.Srs} (hS : SrsRepr S s) (i : Nat) (hi : i < S.g2.length) :
    s.g2Raw[i]? = some (byteArr (S.g2.val[i]'hi).val) := by
  have h := hS.2.1
  have hl : i < s.g2Raw.size := by
    have := congrArg List.length h; simp at this; rw [this]; exact hi
  rw [Array.getElem?_eq_getElem hl, ← Array.getElem_toList (h := hl)]
  simp only [h, List.getElem_map]

theorem srs_g2_none {S : srs.Srs} {s : JamCrypto.Ring.Srs} (hS : SrsRepr S s) (i : Nat) (hi : S.g2.length ≤ i) :
    s.g2Raw[i]? = none := by
  have h := hS.2.1
  have hl : s.g2Raw.size ≤ i := by
    have := congrArg List.length h; simp at this; rw [this]; exact hi
  exact Array.getElem?_eq_none hl

theorem srs_g1_some {S : srs.Srs} {s : JamCrypto.Ring.Srs} (hS : SrsRepr S s) (h0 : 0 < S.g1.length) :
    ∃ g, s.g1[0]? = some g := by
  have hl := hS.1.length_eq
  have : 0 < s.g1.size := by rw [← Array.length_toList, ← hl]; simpa [alloc.vec.Vec.length] using h0
  exact ⟨_, Array.getElem?_eq_getElem this⟩

theorem srs_g1_none {S : srs.Srs} {s : JamCrypto.Ring.Srs} (hS : SrsRepr S s) (h0 : S.g1.length = 0) :
    s.g1[0]? = none := by
  have hl := hS.1.length_eq
  have : s.g1.size = 0 := by rw [← Array.length_toList, ← hl]; simpa [alloc.vec.Vec.length] using h0
  exact Array.getElem?_eq_none (by omega)

theorem optG2_rel (o : Option jam_bls12381.pairing.G2) (w : Option JamCrypto.Pairing.G2) :
    OptG2 o w → OptRel G2Repr o w := by
  cases o <;> cases w <;> exact id

set_option maxHeartbeats 1000000 in
/-- **The ring proof verifier** (jam-lean `Ring.ringProofOk`). -/
theorem ring_proof_ok_spec {K : Type} {inst : jam_hash.Shake128 K} (hK : Shake128Refines inst.shake128)
    {S : srs.Srs} {s : JamCrypto.Ring.Srs} (hS : SrsRepr S s) (dom : Usize) (hd : 0 < dom.val)
    (lbl : Slice U8) (hlbl : lbl.length ≤ 64) (k : JamCrypto.Ring.Consts) (hkl : sbytes lbl = k.label)
    {SD : curve.Aff} (hsd : CAff SD k.seed)
    {CX CY CSEL : jam_bls12381.g1.Aff} {cx cy csel : JamCrypto.G1.Aff} (hcx : AffRepr CX cx)
    (hcy : AffRepr CY cy) (hcsel : AffRepr CSEL csel) {R : curve.Aff} {r : JamCrypto.Ring.Curve.Aff}
    (hr : CAff R r) {P : verify.RingProof} {p : JamCrypto.Ring.RingProof} (hp : RPRepr P p)
    (hev : P.evals.length = 7) :
    verify.ring_proof_ok inst S dom lbl SD CX CY CSEL R P ⦃ b =>
      b = JamCrypto.Ring.ringProofOk s dom.val cx cy csel r p k ⦄ := by
  have hp' := hp
  obtain ⟨hp0, hp1, hp2, hp3, hpe, hp4, hpl, hp5, hp6⟩ := hp'
  unfold verify.ring_proof_ok
  rw [ringProofOk_eq]
  by_cases hg2 : S.g2.length < 2
  · have hlt : alloc.vec.Vec.len S.g2 < 2#usize := by simpa [alloc.vec.Vec.len, alloc.vec.Vec.length] using hg2
    simp only [hlt, ↓reduceIte]
    rw [srs_g2_none hS 1 (by omega)]
    apply ret_ok
    cases (s.g2Raw[0]?.bind JamCrypto.Pairing.G2.decode) <;> rfl
  have hnlt : ¬ alloc.vec.Vec.len S.g2 < 2#usize := by simpa [alloc.vec.Vec.len, alloc.vec.Vec.length] using hg2
  simp only [hnlt, ↓reduceIte]
  step as ⟨emp, hemp⟩
  by_cases h0 : S.g1.length = 0
  · have : emp = true := by cases emp <;> simp_all [alloc.vec.Vec.length]
    simp only [this, ↓reduceIte]
    rw [srs_g1_none hS h0]
    apply ret_ok
    cases (s.g2Raw[0]?.bind JamCrypto.Pairing.G2.decode) <;> cases (s.g2Raw[1]?.bind JamCrypto.Pairing.G2.decode) <;> rfl
  have : emp = false := by cases emp <;> simp_all [alloc.vec.Vec.length]
  simp only [this, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨g, hg⟩ := srs_g1_some hS (by omega)
  obtain ⟨h0', hg0⟩ := srs_g1_get hS hg
  rw [srs_g2_some hS 0 (by omega), srs_g2_some hS 1 (by omega), hg, Option.bind_some, Option.bind_some]
  step as ⟨a, ha⟩
  step as ⟨sa, hsa⟩
  step with g2_decode_spec sa as ⟨o, ho⟩
  rw [hsa, ha, Std.Array.val_to_slice] at ho
  replace ho := optG2_rel _ _ ho
  rcases o with _ | Q
  · rw [optRel_none ho]; exact ret_ok rfl
  obtain ⟨q, hqv, hq⟩ := optRel_some ho
  rw [hqv]
  simp only
  step as ⟨a1, ha1⟩
  step as ⟨sa1, hsa1⟩
  step with g2_decode_spec sa1 as ⟨o1, ho1⟩
  rw [hsa1, ha1, Std.Array.val_to_slice] at ho1
  replace ho1 := optG2_rel _ _ ho1
  rcases o1 with _ | Q1
  · rw [optRel_none ho1]; exact ret_ok rfl
  obtain ⟨q1, hqv1, hq1⟩ := optRel_some ho1
  rw [hqv1]
  simp only
  step with ring_challenges_spec hK hS (by omega) hg lbl hlbl hcx hcy hcsel hr hp hev as
    ⟨alphas, zeta, nus, rnd, hal, hz, hnu, hrn, hrb⟩
  rw [hkl] at hal hz hnu hrn
  have hAL : (challengesOf s g k.label cx cy csel r p).1.length = 7 := by
    simp only [challengesOf]; exact frChallenges_length _ _ _
  generalize challengesOf s g k.label cx cy csel r p = CH at hal hz hnu hrn hAL ⊢
  obtain ⟨AL, z, NU, rn⟩ := CH
  simp only at hal hz hnu hrn hAL ⊢
  step with domain_at_spec dom hd hz as ⟨om, nl, vi, lf, ll, hom, hnl, hvi, hlf, hll⟩
  generalize domainAt dom.val z = DA at hom hnl hvi hlf hll ⊢
  obtain ⟨om', nl', vi', lf', ll'⟩ := DA
  simp only at hom hnl hvi hlf hll ⊢
  have hev' : (alloc.vec.Vec.deref P.evals).length = 7 := by simpa [Slice.length, alloc.vec.Vec.deref] using hev
  have hpe' : FrVec (alloc.vec.Vec.deref P.evals).val p.evals := by simpa [alloc.vec.Vec.deref] using hpe
  step with constraints_at_spec hsd hr (alloc.vec.Vec.deref P.evals) p.evals hpe' hev' hnl hlf hll as ⟨cs, hcs⟩
  step with dot_spec (alloc.vec.Vec.deref alphas) (alloc.vec.Vec.deref cs) AL.toArray _
    (by simpa [alloc.vec.Vec.deref] using hal) (by simpa [alloc.vec.Vec.deref] using hcs) as ⟨f, hf⟩
  step with radd hf hpl as ⟨f1, hf1⟩
  step with rmul hf1 hvi as ⟨qz, hqz⟩
  step as ⟨y, hy⟩
  step with copy_frs_loop_spec P.evals (alloc.vec.Vec.new fr.Fr) 0#usize (by simp) (by simp) as ⟨ys, hys⟩
  step as ⟨ys1, hys1⟩
  have hys1v : ys1.val = P.evals.val ++ [qz] := by rw [hys1, hys]; simp [alloc.vec.Vec.new]
  have hysv := frVec_push hpe hqz
  rw [← hys1v] at hysv
  have hcols : List.Forall₂ AffRepr (alloc.vec.Vec.deref (alloc.slice.Slice.into_vec y)).val
      [cx, cy, csel, p.cBits, p.cIpa, p.cAx, p.cAy, p.cQuot] := by
    rw [hy]; simp only [alloc.vec.Vec.deref, into_vec_val, Std.Array.make]
    exact .cons hcx (.cons hcy (.cons hcsel (.cons hp0 (.cons hp1 (.cons hp2 (.cons hp3 (.cons hp4 .nil)))))))
  step with combine_spec _ (alloc.vec.Vec.deref nus) _ hcols NU.toArray (by simpa [alloc.vec.Vec.deref] using hnu)
    as ⟨cl, hcl⟩
  step as ⟨s7, hs7⟩
  have hl3 : List.Forall₂ AffRepr s7.val [p.cIpa, p.cAx, p.cAy] := by
    rw [hs7]; simp only [Std.Array.to_slice, Std.Array.make]
    exact .cons hp1 (.cons hp2 (.cons hp3 .nil))
  have hall : 3 ≤ (alloc.vec.Vec.deref alphas).length := by
    have := hal.1; simp [Slice.length, alloc.vec.Vec.deref] at this ⊢
    omega
  step with lin_scalars_spec (alloc.vec.Vec.deref alphas) AL (by simpa [alloc.vec.Vec.deref] using hal) hall
    (alloc.vec.Vec.deref P.evals) p.evals hpe' hev' hnl as ⟨v, hv⟩
  step with combine_spec s7 (alloc.vec.Vec.deref v) _ hl3 _ (by simpa [alloc.vec.Vec.deref] using hv) as ⟨lin, hlin⟩
  step as ⟨a2, ha2⟩
  rw [ha2] at *
  step with rmul hz hom as ⟨f2, hf2⟩
  step with dot_spec (alloc.vec.Vec.deref nus) (alloc.vec.Vec.deref ys1) NU.toArray _
    (by simpa [alloc.vec.Vec.deref] using hnu) (by simpa [alloc.vec.Vec.deref] using hysv) as ⟨f3, hf3⟩
  have hrq : limbsVal rnd.val < JamCrypto.Bandersnatch.q := by
    rw [← Rq]; exact lt_trans hrb (by rw [Spec.Ring.R_val]; norm_num)
  rw [hrn] at hrq
  apply WP.spec_mono (kzg_ok_spec hg0 hq hq1 hcl hlin hp hz hf2 hf3 rnd (by rw [hrn]; exact hrq))
  intro b hb
  rw [hb, hrn]
  simp only [List.toList_toArray, Array.toList_push]

/-! ## Verification -/

theorem sub_loop_spec (bs : Slice U8) (off n : Usize) (v : alloc.vec.Vec U8) (i : Usize) (hi : i.val ≤ n.val)
    (hb : off.val + n.val ≤ bs.length) (hl : v.length + (n.val - i.val) ≤ Usize.max) :
    verify.sub_loop bs off n v i ⦃ r => r.val = v.val ++ (bs.val.drop (off.val + i.val)).take (n.val - i.val) ⦄ := by
  unfold verify.sub_loop
  split
  · step as ⟨i1, hi1⟩
    step as ⟨x, hx⟩
    step as ⟨v1, hv1⟩
    step as ⟨i3, hi3⟩
    step with sub_loop_spec bs off n v1 i3 (by scalar_tac) hb (by simp [hv1]; scalar_tac) as ⟨r, hr⟩
    rw [hr, hv1, hi3]
    have hlt : off.val + i.val < bs.val.length := by scalar_tac
    rw [show n.val - i.val = (n.val - (i.val + 1)) + 1 by scalar_tac, List.drop_eq_getElem_cons hlt,
      List.take_succ_cons, show off.val + (i.val + 1) = off.val + i.val + 1 by ring]
    simp [hx, hi1]
  · have : n.val - i.val = 0 := by scalar_tac
    simp [this]
termination_by n.val - i.val
decreasing_by scalar_decr_tac

/-- `n` octets of `bs` from `off`. -/
theorem sub_spec (bs : Slice U8) (off n : Usize) (hb : off.val + n.val ≤ bs.length) :
    verify.sub bs off n ⦃ r => sbytes (alloc.vec.Vec.deref r) = ((sbytes bs).drop off.val).take n.val ⦄ := by
  unfold verify.sub
  step with sub_loop_spec bs off n (alloc.vec.Vec.new U8) 0#usize (by simp) hb (by simp; scalar_tac) as ⟨r, hr⟩
  simp [sbytes, Refines.JamBandersnatch.deref_val, hr, List.map_drop, List.map_take]

theorem arr32_loop_spec (bs : Slice U8) (off : Usize) (a : Std.Array U8 32#usize) (i : Usize) (hi : i.val ≤ 32)
    (hb : off.val + 32 ≤ bs.length) (ha : a.val.take i.val = (bs.val.drop off.val).take i.val) :
    verify.arr32_loop bs off a i ⦃ r => r.val = (bs.val.drop off.val).take 32 ⦄ := by
  unfold verify.arr32_loop
  split
  · step as ⟨i1, hi1⟩
    step as ⟨x, hx⟩
    step as ⟨a1, ha1⟩
    step as ⟨i3, hi3⟩
    apply arr32_loop_spec bs off a1 i3 (by scalar_tac) hb
    rw [hi3, ha1, Std.Array.set_val_eq]
    have hil : i.val < a.val.length := by simp; scalar_tac
    have hbl : i.val < (bs.val.drop off.val).length := by simp [Slice.length] at hb ⊢; scalar_tac
    rw [List.take_succ, List.take_succ, List.take_set_of_le (by omega), ha]
    congr 1
    rw [List.getElem?_set_self hil, List.getElem?_eq_getElem hbl, List.getElem_drop, hx]; simp [hi1]
  · have : i.val = 32 := by scalar_tac
    rw [this] at ha
    simp only [WP.spec_ok]
    rw [← ha, List.take_of_length_le (by simp)]
termination_by 32 - i.val
decreasing_by scalar_decr_tac

/-- The 32 octets of `bs` from `off`, as an array. -/
theorem arr32_spec (bs : Slice U8) (off : Usize) (hb : off.val + 32 ≤ bs.length) :
    verify.arr32 bs off ⦃ a => abytes a = ((sbytes bs).drop off.val).take 32 ⦄ := by
  unfold verify.arr32
  apply WP.spec_mono (arr32_loop_spec bs off _ 0#usize (by simp) hb (by simp))
  intro a ha
  simp [abytes, sbytes, ha, List.map_drop, List.map_take]

theorem optPt_rel (o : Option jam_bandersnatch.edwards.Point) (w : Option JamCrypto.Point) :
    Refines.JamBandersnatch.OptPt o w → OptRel Refines.JamBandersnatch.PtRepr o w := by
  cases o <;> cases w <;> exact id

theorem optCAff_rel (o : Option curve.Aff) (w : Option JamCrypto.Ring.Curve.Aff) :
    OptCAff o w → OptRel CAff o w := by
  cases o <;> cases w <;> exact id

theorem optRP_rel (o : Option verify.RingProof) (w : Option JamCrypto.Ring.RingProof) :
    OptRP o w → OptRel RPRepr o w := by
  cases o <;> cases w <;> exact id

/-- Steps through an optional value related to jam-lean's by `OptRel` inside `optCase`: `none`
    gives `false` on both sides. -/
macro "vcase" o:ident ho:ident " => " a:ident b:ident h:ident : tactic => `(tactic| (
  rcases $o:ident with _ | $a:ident
  · rw [optRel_none $ho, Refines.JamBandersnatch.optCase_none]; exact ret_ok rfl
  obtain ⟨$b:ident, hv, $h:ident⟩ := optRel_some $ho
  rw [hv, Refines.JamBandersnatch.optCase_some]
  simp only))

set_option maxHeartbeats 1000000 in
/-- **Ring VRF verification** (GP v0.8.1 Appendix G; VRF spec Draft 35 §5): the Rust `verify081`
returns jam-lean's `Ring.verify081 s ringSize root ctx msg proof .vectors`, given that the SHA-512
and SHAKE128 parameters compute jam-lean's (`Sha512Refines`, `Shake128Refines`), the SRS `S`
represents jam-lean's `s` (`SrsRepr`, which `srs::parse` establishes: `srs_parse_spec`), the ring
size leaves the domain within `2^30`, and the context and message are short enough for the octet
vectors built from them to fit a `usize`. -/
theorem verify081_spec {H K : Type} {ih : jam_hash.Sha512 H} {ik : jam_hash.Shake128 K}
    (hH : Sha512Refines ih.sha512) (hK : Shake128Refines ik.shake128)
    {S : srs.Srs} {s : JamCrypto.Ring.Srs} (hS : SrsRepr S s) (ringSize : Usize)
    (hrs : ringSize.val + 257 ≤ 2 ^ 30) (root ctx msg proof : Slice U8)
    (hc : ctx.length + 156 ≤ Usize.max) (hm : msg.length + 300 ≤ Usize.max) :
    verify.verify081 ih ik S ringSize root ctx msg proof ⦃ b =>
      b = JamCrypto.Ring.verify081 s ringSize.val (sbytes root) (sbytes ctx) (sbytes msg) (sbytes proof) .vectors ⦄ := by
  unfold verify.verify081
  rw [verify081_eq]
  by_cases hl : root.length = 144 ∧ proof.length = 784
  · obtain ⟨hr144, hp784⟩ := hl
    have h1 : ¬ (Slice.len root != 144#usize) = true := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not]; apply UScalar.eq_of_val_eq; simp [hr144]
    have h2 : ¬ (Slice.len proof != 784#usize) = true := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not]; apply UScalar.eq_of_val_eq; simp [hp784]
    simp only [Bool.not_eq_true] at h1 h2
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by simp [hr144], by simp [hp784]⟩)]
    have hrl : (sbytes root).length = 144 := by simp [hr144]
    have hpl : (sbytes proof).length = 784 := by simp [hp784]
    have hrv : root.val.length = 144 := by simpa [Slice.length] using hr144
    have hpv' : proof.val.length = 784 := by simpa [Slice.length] using hp784
    step with sub_spec root 0#usize 48#usize (by simp [Slice.length]; omega) as ⟨v, hv⟩
    step with decompress_spec (alloc.vec.Vec.deref v) as ⟨o, ho⟩
    rw [hv] at ho; simp only [List.drop_zero] at ho
    replace ho := optAff_rel _ _ ho
    vcase o ho => CX cx hcx
    step with sub_spec root 48#usize 48#usize (by simp [Slice.length]; omega) as ⟨v1, hv1⟩
    step with decompress_spec (alloc.vec.Vec.deref v1) as ⟨o, ho⟩
    rw [hv1] at ho
    replace ho := optAff_rel _ _ ho
    vcase o ho => CY cy hcy
    step with sub_spec root 96#usize 48#usize (by simp [Slice.length]; omega) as ⟨v2, hv2⟩
    step with decompress_spec (alloc.vec.Vec.deref v2) as ⟨o, ho⟩
    rw [hv2, List.take_of_length_le (by simp [hrv])] at ho
    replace ho := optAff_rel _ _ ho
    vcase o ho => CSEL csel hcsel
    step with Refines.JamBandersnatch.decode_at_spec proof 0#usize (by simp [Slice.length]; omega) as ⟨o, ho⟩
    simp only [List.drop_zero] at ho
    replace ho := optPt_rel _ _ ho
    vcase o ho => OUT out hout
    step with sub_spec proof 32#usize 160#usize (by simp [Slice.length]; omega) as ⟨v3, hv3⟩
    step with Refines.JamBandersnatch.proof_decode_spec (alloc.vec.Vec.deref v3) as ⟨o, ho⟩
    rw [hv3] at ho
    rcases o with _ | ⟨PK, RR, OK, sv, sbv⟩
    · generalize JamCrypto.Bandersnatch.Pedersen.Proof.decode (((sbytes proof).drop 32).take 160) = D at ho ⊢
      cases D
      · rw [Refines.JamBandersnatch.optCase_none]; exact ret_ok rfl
      · exact absurd ho id
    generalize hD : JamCrypto.Bandersnatch.Pedersen.Proof.decode (((sbytes proof).drop 32).take 160) = D at ho ⊢
    rcases D with _ | ped
    · exact absurd ho id
    obtain ⟨hPK, hRR, hOK, hsv, hsbv⟩ := ho
    rw [Refines.JamBandersnatch.optCase_some]
    simp only
    step with sub_spec proof 192#usize 592#usize (by simp [Slice.length]; omega) as ⟨v4, hv4⟩
    step with decode_ring_proof_spec (alloc.vec.Vec.deref v4) as ⟨o, ho⟩
    rw [hv4, List.take_of_length_le (by simp [hpv'])] at ho
    replace ho := optRP_rel _ _ ho
    have hrp7 : ∀ rp, JamCrypto.Ring.decodeRingProof ((sbytes proof).drop 192) = some rp → rp.evals.size = 7 :=
      fun rp h => decodeRingProof_evals _ rp h
    rcases o with _ | RP
    · rw [optRel_none ho, Refines.JamBandersnatch.optCase_none]; exact ret_ok rfl
    obtain ⟨rp, hrpv, hrp⟩ := optRel_some ho
    have hev7 := hrp7 rp hrpv
    rw [hrpv, Refines.JamBandersnatch.optCase_some]
    simp only
    step with Refines.JamBandersnatch.hash_to_curve_spec hH ctx hc as ⟨o, ho⟩
    have ectx : Refines.JamBandersnatch.toBytes ctx.val = sbytes ctx := rfl
    rw [ectx] at ho
    replace ho := optPt_rel _ _ ho
    vcase o ho => INP inp hinp
    step with Refines.JamBandersnatch.pedersen_verify_spec hH hinp hout hPK hRR hOK sv sbv hsv hsbv msg hm as ⟨b, hb⟩
    subst hb
    by_cases hpv : JamCrypto.Bandersnatch.Pedersen.verify inp out (sbytes msg) ped .vectors = false
    · simp only [hpv, Bool.false_eq_true, ↓reduceIte]; exact ret_ok rfl
    have hpt : JamCrypto.Bandersnatch.Pedersen.verify inp out (sbytes msg) ped .vectors = true := by simpa using hpv
    simp only [hpt, ↓reduceIte, Bool.true_eq_false]
    step with arr32_spec proof 32#usize (by simp [Slice.length]; omega) as ⟨a, ha⟩
    step with decode_spec a as ⟨o, ho⟩
    rw [ha] at ho
    replace ho := optCAff_rel _ _ ho
    vcase o ho => PKC pkc hpkc
    step with domain_size_spec ringSize hrs as ⟨dom, hdom⟩
    have hg1l : S.g1.length = s.g1.size := by
      have := hS.1.length_eq; simpa [alloc.vec.Vec.length] using this
    by_cases hlt : s.g1.size < JamCrypto.Ring.domainSize ringSize.val
    · have : alloc.vec.Vec.len S.g1 < dom := by
        simp only [alloc.vec.Vec.len]; scalar_tac
      simp only [this, ↓reduceIte, hlt]; exact ret_ok rfl
    have : ¬ alloc.vec.Vec.len S.g1 < dom := by
      simp only [alloc.vec.Vec.len]; scalar_tac
    simp only [this, ↓reduceIte, hlt]
    step as ⟨s6, hs6⟩
    step with accumulator_base_spec as ⟨seed, hseed⟩
    rw [← hdom]
    have hevl : RP.evals.length = 7 := by
      have := hrp.2.2.2.2.1.1; simp only [alloc.vec.Vec.length]; rw [this, hev7]
    exact ring_proof_ok_spec hK hS dom (by rw [hdom]; exact nextPow2_pos _) s6 (by simp [hs6])
      JamCrypto.Ring.Consts.v081Vectors (by rw [hs6]; exact suite_label) hseed hcx hcy hcsel hpkc hrp hevl
  · have h1 : (Slice.len root != 144#usize || Slice.len proof != 784#usize) = true := by
      by_cases hr : root.length = 144
      · have hp : ¬ proof.length = 784 := fun h => hl ⟨hr, h⟩
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq]; right; intro h; apply hp
        have := congrArg UScalar.val h; simpa using this
      · simp only [Bool.or_eq_true, bne_iff_ne, ne_eq]; left; intro h; apply hr
        have := congrArg UScalar.val h; simpa using this
    have h2 : ¬ ((sbytes root).length = 144 ∧ (sbytes proof).length = 784) := by simpa using hl
    rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
    by_cases hr : root.length = 144
    · have hr' : ¬ (Slice.len root != 144#usize) = true := by
        simp only [bne_iff_ne, ne_eq, Decidable.not_not]; apply UScalar.eq_of_val_eq; simp [hr]
      have hp : (Slice.len proof != 784#usize) = true := by
        rw [bne_iff_ne]; intro h; apply hl; refine ⟨hr, ?_⟩; have := congrArg UScalar.val h; simpa using this
      simp only [Bool.not_eq_true] at hr'
      simp only [hr', hp, Bool.false_eq_true, ↓reduceIte]; exact ret_ok rfl
    · have hr' : (Slice.len root != 144#usize) = true := by
        rw [bne_iff_ne]; intro h; apply hr; have := congrArg UScalar.val h; simpa using this
      simp only [hr', ↓reduceIte]; exact ret_ok rfl

/-- **Ring VRF verification for JAM** (GP v0.8.1, domain 2048): `verify::verify` is jam-lean's
`Ring.verify081 s (keysetSize domain081) … .vectors`, the closed model's `bsRingVerify`
(`Ring.crypto s V c .v081 domain081 .vectors`). -/
theorem ring_verify_spec {H K : Type} {ih : jam_hash.Sha512 H} {ik : jam_hash.Shake128 K}
    (hH : Sha512Refines ih.sha512) (hK : Shake128Refines ik.shake128)
    {S : srs.Srs} {s : JamCrypto.Ring.Srs} (hS : SrsRepr S s) (root ctx msg proof : Slice U8)
    (hc : ctx.length + 156 ≤ Usize.max) (hm : msg.length + 300 ≤ Usize.max) :
    verify.verify ih ik S root ctx msg proof ⦃ b =>
      b = JamCrypto.Ring.verify081 s (JamCrypto.Ring.keysetSize JamCrypto.Ring.domain081)
        (sbytes root) (sbytes ctx) (sbytes msg) (sbytes proof) .vectors ⦄ := by
  unfold verify.verify
  step with keyset_size_spec 2048#usize (by simp) as ⟨i, hi⟩
  have hi' : i.val = JamCrypto.Ring.keysetSize JamCrypto.Ring.domain081 := by
    rw [hi]; rfl
  rw [← hi']
  exact verify081_spec hH hK hS i (by rw [hi', keyset_2048]; norm_num) root ctx msg proof hc hm

/-- With the selector cache precomputed by `Ring.withSelectors`, verification is the same. -/
theorem ring_verify_withSelectors_spec {H K : Type} {ih : jam_hash.Sha512 H} {ik : jam_hash.Shake128 K}
    (hH : Sha512Refines ih.sha512) (hK : Shake128Refines ik.shake128)
    {S : srs.Srs} {s : JamCrypto.Ring.Srs} (hS : SrsRepr S s) (sizes : List Nat) (root ctx msg proof : Slice U8)
    (hc : ctx.length + 156 ≤ Usize.max) (hm : msg.length + 300 ≤ Usize.max) :
    verify.verify ih ik S root ctx msg proof ⦃ b =>
      b = JamCrypto.Ring.verify081 (JamCrypto.Ring.withSelectors s sizes)
        (JamCrypto.Ring.keysetSize JamCrypto.Ring.domain081)
        (sbytes root) (sbytes ctx) (sbytes msg) (sbytes proof) .vectors ⦄ := by
  rw [verify081_withSelectors]
  exact ring_verify_spec hH hK hS root ctx msg proof hc hm

/-- The hypotheses are satisfiable: with the model SHA-512 and SHAKE128 instances (jam-lean's own
functions), `ring_verify_spec` applies to every SRS that `srs::parse` returns. -/
theorem ring_verify_model {S : srs.Srs} {s : JamCrypto.Ring.Srs} (hS : SrsRepr S s) (root ctx msg proof : Slice U8)
    (hc : ctx.length + 156 ≤ Usize.max) (hm : msg.length + 300 ≤ Usize.max) :
    verify.verify Bridge.sha512Inst Bridge.shake128Inst S root ctx msg proof ⦃ b =>
      b = JamCrypto.Ring.verify081 s (JamCrypto.Ring.keysetSize JamCrypto.Ring.domain081)
        (sbytes root) (sbytes ctx) (sbytes msg) (sbytes proof) .vectors ⦄ :=
  ring_verify_spec Bridge.sha512Refines_model Bridge.shake128Refines_model hS root ctx msg proof hc hm

/-- The hash hypotheses discharged: with jam-hash's proved instances (`jam_hash::Sha512Impl`,
`jam_hash::Shake`, by `sha512_sha512Refines` and `shake_shake128Refines`), `verify::verify` is
jam-lean's `Ring.verify081` on every SRS that `srs::parse` returns, with no hash hypothesis left. -/
theorem ring_verify_proved {S : srs.Srs} {s : JamCrypto.Ring.Srs} (hS : SrsRepr S s) (root ctx msg proof : Slice U8)
    (hc : ctx.length + 156 ≤ Usize.max) (hm : msg.length + 300 ≤ Usize.max) :
    verify.verify jam_hash.sha512.Sha512Impl.Insts.Jam_hashSha512 jam_hash.shake.Shake.Insts.Jam_hashShake128
      S root ctx msg proof ⦃ b =>
      b = JamCrypto.Ring.verify081 s (JamCrypto.Ring.keysetSize JamCrypto.Ring.domain081)
        (sbytes root) (sbytes ctx) (sbytes msg) (sbytes proof) .vectors ⦄ :=
  ring_verify_spec Refines.JamHash.Sha512.sha512_sha512Refines Refines.JamHash.Shake.shake_shake128Refines
    hS root ctx msg proof hc hm

/-- `ring_verify_spec` on the closed 2048-point witness SRS (`srsRepr_witness`), whose G2 points are
the shipped SRS's: verification gets past the domain-size check and G2 decoding to the KZG check. -/
theorem ring_verify_witness {H K : Type} {ih : jam_hash.Sha512 H} {ik : jam_hash.Shake128 K}
    (hH : Sha512Refines ih.sha512) (hK : Shake128Refines ik.shake128) (root ctx msg proof : Slice U8)
    (hc : ctx.length + 156 ≤ Usize.max) (hm : msg.length + 300 ≤ Usize.max) :
    verify.verify ih ik srsWitness root ctx msg proof ⦃ b =>
      b = JamCrypto.Ring.verify081 srsWitnessL (JamCrypto.Ring.keysetSize JamCrypto.Ring.domain081)
        (sbytes root) (sbytes ctx) (sbytes msg) (sbytes proof) .vectors ⦄ :=
  ring_verify_spec hH hK srsRepr_witness root ctx msg proof hc hm

end Refines.JamRing
