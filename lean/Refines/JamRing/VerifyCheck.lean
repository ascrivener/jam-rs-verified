import Refines.JamRing.Verify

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
theorem ring_proof_ok_spec {K : Type} {inst : verify.Shake128 K} (hK : Shake128Refines inst.shake128)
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

end Refines.JamRing
