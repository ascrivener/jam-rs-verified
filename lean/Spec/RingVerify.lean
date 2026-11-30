import Spec.Ring
import Spec.Pedersen
import JamCrypto.RingVerify081
import Spec.ByteArray

/-! # Characterisation of jam-lean's ring VRF verification (`JamCrypto.Ring.verify081`)

The refinement proofs of `crates/jam-ring/src/verify.rs` use jam-lean's ring verification only
through these lemmas: SHAKE128's output length, the transcript's operations on its octets,
`ringProofOk` and `verify081` restated from named pieces, and the ring proof's decoding. -/

namespace Spec.RingVerify

open JamCrypto JamCrypto.Fr JamCrypto.Ring

/-- An invariant of every state a  loop passes through holds at its end. -/
theorem forIn_inv {α σ : Type} (l : List α) (P : σ → Prop) (init : σ) (b : α → σ → Id (ForInStep σ))
    (h0 : P init) (hb : ∀ a s, P s → P (b a s).run.value) : P (forIn (m := Id) l init b).run := by
  induction l generalizing init with
  | nil => exact h0
  | cons x l ih =>
    simp only [List.forIn_cons]
    have := hb x init h0
    cases h : b x init with
    | done s => rw [h] at this; exact this
    | yield s => rw [h] at this; exact ih s this

/-- SHAKE128 returns at most the octets asked for. -/
theorem shake128_length_le (m : List UInt8) (n : Nat) : (shake128 m n).length ≤ n := by
  unfold shake128
  simp only [Id.run, bind, pure]
  rw [Array.length_toList]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine forIn_inv (P := fun (s : Array UInt64 × Array UInt8) => s.2.size ≤ n) _ _ _ (by simp) ?_
  intro _ s hs
  have hin : ∀ (a : Array UInt64) (o : Array UInt8), o.size ≤ n →
      (forIn (m := Id) [:168] o fun k o' =>
        if o'.size < n then ForInStep.yield (o'.push (a[k / 8]! >>> (8 * (k % 8)).toUInt64).toUInt8)
        else ForInStep.yield o').run.size ≤ n := by
    intro a o ho
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    refine forIn_inv (P := fun (o : Array UInt8) => o.size ≤ n) _ _ _ ho ?_
    intro _ o' ho'
    split <;> simp only [Id.run, ForInStep.value, Array.size_push] <;> omega
  split <;> exact hin _ _ hs

/-- A `for` loop over `List.range' a k` whose body always yields keeps an index-dependent invariant. -/
theorem forIn_range'_inv' {σ : Type} (P : Nat → σ → Prop) (a k : Nat) (init : σ)
    (b : Nat → σ → Id (ForInStep σ)) (h0 : P a init)
    (hb : ∀ i s, a ≤ i → i < a + k → P i s → ∃ s', b i s = ForInStep.yield s' ∧ P (i + 1) s') :
    P (a + k) (forIn (m := Id) (List.range' a k) init b).run := by
  induction k generalizing a init with
  | zero => simpa using h0
  | succ k ih =>
    rw [List.range'_succ, List.forIn_cons]
    obtain ⟨s', hs', hp⟩ := hb a init (by omega) (by omega) h0
    rw [hs']
    have := ih (a + 1) s' hp (fun i s h1 h2 hs => hb i s (by omega) (by omega) hs)
    rw [show a + 1 + k = a + (k + 1) by omega] at this
    exact this

theorem forIn_range'_ind {σ : Type} (P : Nat → σ → Prop) (Q : σ → Prop) (a k : Nat) (init : σ)
    (b : Nat → σ → Id (ForInStep σ)) (h0 : P a init)
    (hb : ∀ i s, a ≤ i → i < a + k → P i s → ∃ s', b i s = ForInStep.yield s' ∧ P (i + 1) s')
    (hQ : ∀ s, P (a + k) s → Q s) : Q (forIn (m := Id) (List.range' a k) init b).run :=
  hQ _ (forIn_range'_inv' P a k init b h0 hb)

/-- SHAKE128 returns exactly the octets asked for. -/
theorem shake128_length (m : List UInt8) (n : Nat) : (shake128 m n).length = n := by
  unfold shake128
  simp only [Id.run, bind, pure]
  rw [Array.length_toList]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hin : ∀ (a : Array UInt64) (o : Array UInt8) (c : Nat), o.size = min n c →
      (forIn (m := Id) [:168] o fun k o' =>
        if o'.size < n then ForInStep.yield (o'.push (a[k / 8]! >>> (8 * (k % 8)).toUInt64).toUInt8)
        else ForInStep.yield o').run.size = min n (c + 168) := by
    intro a o c ho
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    refine forIn_range'_ind (P := fun j (o : Array UInt8) => o.size = min n (c + j))
      (Q := fun (o : Array UInt8) => o.size = min n (c + 168)) 0 _ o _ (by simpa using ho) ?_ ?_
    · intro j o' _ _ ho'
      split
      · exact ⟨_, rfl, by simp only [Array.size_push]; omega⟩
      · exact ⟨_, rfl, by omega⟩
    · intro o' h; simpa [Std.Legacy.Range.size] using h
  refine forIn_range'_ind (P := fun i (s : Array UInt64 × Array UInt8) => s.2.size = min n (168 * i))
    (Q := fun (s : Array UInt64 × Array UInt8) => s.2.size = n) 0 _ _ _ (by simp) ?_ ?_
  · intro i s _ _ hs
    split
    · exact ⟨_, rfl, (hin s.1 s.2 _ hs).trans (by congr 1)⟩
    · exact ⟨_, rfl, (hin s.1 s.2 _ hs).trans (by congr 1)⟩
  · intro s h
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, Nat.zero_add] at h
    rw [h]
    omega

/-! ## The transcript on its octets -/

theorem frLE_eq (x : Nat) : frLE x = Field.toLE 32 x := rfl


theorem write_rev (t : Transcript) (bs : List UInt8) : (t.write bs).rev = bs.reverse ++ t.rev := rfl

theorem write_length (t : Transcript) (bs : List UInt8) :
    (t.write bs).length = some (t.length.getD 0 + bs.length) := rfl

theorem separate_some (t : Transcript) (l : Nat) (h : t.length = some l) :
    t.separate = { rev := ([(l >>> 24) % 256, (l >>> 16) % 256, (l >>> 8) % 256, l % 256].map UInt8.ofNat).reverse ++ t.rev,
                   length := none } := by
  unfold Transcript.separate; rw [h]; rfl

theorem separate_none (t : Transcript) (h : t.length = none) : t.separate = t := by
  unfold Transcript.separate; rw [h]

theorem label_eq (t : Transcript) (l : List UInt8) : t.label l = ((t.separate).write l).separate := rfl

theorem append_eq (t : Transcript) (l : List UInt8) : t.append l = t.label l := rfl

theorem new_eq (l : List UInt8) : Transcript.new l = ({} : Transcript).label l := rfl

theorem empty_eq : ({} : Transcript) = ⟨[], none⟩ := rfl

theorem challenge_eq (t : Transcript) (l : List UInt8) (n : Nat) : t.challenge l n =
    (shake128 ((t.label l).write "challenge".toUTF8.toList).rev.reverse n,
     ((t.label l).write "challenge".toUTF8.toList).separate) := rfl


theorem frChallenge_eq (t : Transcript) (l : String) :
    frChallenge t l = (Field.ofBE (t.challenge l.toUTF8.toList 48).1 % R, (t.challenge l.toUTF8.toList 48).2) := rfl

/-- One step of `frChallenges`: the transcript after a challenge, and the challenges so far. -/
def chStep (l : String) (s : Transcript × Array Nat) : Transcript × Array Nat :=
  ((frChallenge s.1 l).2, s.2.push (frChallenge s.1 l).1)

/-- `frChallenges` as an iterate. -/
theorem frChallenges_eq (t : Transcript) (l : String) (n : Nat) : frChallenges t l n =
    (((chStep l)^[n] (t, #[])).2.toList, ((chStep l)^[n] (t, #[])).1) := by
  unfold frChallenges
  simp only [Id.run, bind, pure]
  rw [Spec.Ring.range_forIn]
  have := Spec.Ring.forIn_iter (List.range' 0 n) (chStep l) (t, #[])
  simp only [List.length_range', pure] at this
  unfold chStep at this
  rw [this]
  rfl

theorem chStep_iter_size (l : String) (n : Nat) (s : Transcript × Array Nat) :
    ((chStep l)^[n] s).2.size = s.2.size + n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih]; simp [chStep]; omega

theorem frChallenges_length (t : Transcript) (l : String) (n : Nat) : (frChallenges t l n).1.length = n := by
  rw [frChallenges_eq]; simp [chStep_iter_size]

/-- A string's UTF-8 octets, from its characters' encoding. -/
theorem utf8_eq (s : String) (l : List UInt8) (h : s.toList.utf8Encode = l.toByteArray) : s.toUTF8.toList = l := by
  rw [String.toUTF8_eq_toByteArray, ← String.utf8Encode_toList, h, Spec.toList_eq_data, List.data_toByteArray]

theorem labels_eq : "vk".toUTF8.toList = [118, 107] ∧
    "instance".toUTF8.toList = [105, 110, 115, 116, 97, 110, 99, 101] ∧
    "committed_cols".toUTF8.toList = [99, 111, 109, 109, 105, 116, 116, 101, 100, 95, 99, 111, 108, 115] ∧
    "constraints_aggregation".toUTF8.toList =
      [99, 111, 110, 115, 116, 114, 97, 105, 110, 116, 115, 95, 97, 103, 103, 114, 101, 103, 97, 116, 105, 111, 110] ∧
    "quotient".toUTF8.toList = [113, 117, 111, 116, 105, 101, 110, 116] ∧
    "evaluation_point".toUTF8.toList = [101, 118, 97, 108, 117, 97, 116, 105, 111, 110, 95, 112, 111, 105, 110, 116] ∧
    "register_evaluations".toUTF8.toList =
      [114, 101, 103, 105, 115, 116, 101, 114, 95, 101, 118, 97, 108, 117, 97, 116, 105, 111, 110, 115] ∧
    "shifted_linearization_evaluation".toUTF8.toList = [115, 104, 105, 102, 116, 101, 100, 95, 108, 105, 110, 101,
      97, 114, 105, 122, 97, 116, 105, 111, 110, 95, 101, 118, 97, 108, 117, 97, 116, 105, 111, 110] ∧
    "kzg_aggregation".toUTF8.toList = [107, 122, 103, 95, 97, 103, 103, 114, 101, 103, 97, 116, 105, 111, 110] ∧
    "kzg_proof_zeta".toUTF8.toList = [107, 122, 103, 95, 112, 114, 111, 111, 102, 95, 122, 101, 116, 97] ∧
    "kzg_proof_zeta_omega".toUTF8.toList =
      [107, 122, 103, 95, 112, 114, 111, 111, 102, 95, 122, 101, 116, 97, 95, 111, 109, 101, 103, 97] ∧
    "transcript_rng".toUTF8.toList = [116, 114, 97, 110, 115, 99, 114, 105, 112, 116, 95, 114, 110, 103] ∧
    "challenge".toUTF8.toList = [99, 104, 97, 108, 108, 101, 110, 103, 101] ∧
    Consts.v081Vectors.label =
      [66, 97, 110, 100, 101, 114, 115, 110, 97, 116, 99, 104, 45, 83, 72, 65, 53, 49, 50, 45, 69, 76, 76, 50, 45, 118, 49] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply utf8_eq; simp [List.utf8Encode, String.utf8EncodeChar])

/-! ## The ring proof verifier from named pieces -/
/-- The transcript part of `ringProofOk`: the constraint weights, $\zeta$, the opening weights and
    the random weight. -/
def challengesOf (srs : Srs) (g1 : G1.Aff) (label : List UInt8) (cx cy csel : G1.Aff) (result : Curve.Aff)
    (p : RingProof) : List Nat × Nat × List Nat × Nat :=
  let unc := G1.encodeUncompressed
  let lbl (s : String) := s.toUTF8.toList
  let vk := unc g1 ++ (srs.g2Raw[0]!).toList ++ (srs.g2Raw[1]!).toList ++ unc cx ++ unc cy ++ unc csel
  let t := (Transcript.new label).label (lbl "vk") |>.append vk
  let t := t.label (lbl "instance") |>.append (frLE result.x ++ frLE result.y)
  let t := t.label (lbl "committed_cols") |>.append (unc p.cBits ++ unc p.cIpa ++ unc p.cAx ++ unc p.cAy)
  let (alphas, t) := frChallenges t "constraints_aggregation" 7
  let t := t.label (lbl "quotient") |>.append (unc p.cQuot)
  let (zeta, t) := frChallenge t "evaluation_point"
  let t := t.label (lbl "register_evaluations") |>.append (p.evals.toList.map frLE).flatten
  let t := t.label (lbl "shifted_linearization_evaluation") |>.append (frLE p.linAtZetaOmega)
  let (nus, t) := frChallenges t "kzg_aggregation" 8
  let t := t.label (lbl "kzg_proof_zeta") |>.append (unc p.proofZeta)
  let t := t.label (lbl "kzg_proof_zeta_omega") |>.append (unc p.proofZetaOmega)
  let (rbs, _) := t.challenge (lbl "transcript_rng") 16
  (alphas, zeta, nus, Field.ofLE rbs)

/-- The domain at $\zeta$: $\omega$, "not last", the inverse vanishing polynomial, $L_{first}$,
    $L_{last}$. -/
def domainAt (dom zeta : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let om := omega dom
  let omInv := inv om
  let zn1 := sub (pow zeta dom) 1
  let prod := mul (mul (sub zeta omInv) (sub zeta (pow omInv 2))) (sub zeta (pow omInv 3))
  let notLast := sub zeta (pow omInv 4)
  let vanInv := mul prod (inv zn1)
  let znN := mul zn1 (inv dom)
  let lFirst := mul znN (inv (sub zeta 1))
  let lLast := mul znN (inv (sub (mul (pow om 4) zeta) 1))
  (om, notLast, vanInv, lFirst, lLast)

/-- The seven constraints at $\zeta$. -/
def constraintsAt (seed result : Curve.Aff) (e : Array Nat) (notLast lFirst lLast : Nat) : List Nat :=
  let (px, py, sel, b, ipa, ax, ay) := (e[0]!, e[1]!, e[2]!, e[3]!, e[4]!, e[5]!, e[6]!)
  let sr := (Curve.addE seed.toExt result.toExt).toAff
  let nb := sub 1 b
  let c0 := mul (sub (Fr.neg ipa) (mul sel b)) notLast
  let c1 := mul (sub (Fr.neg (mul b (add (mul ax ay) (mul px py)))) (mul nb ax)) notLast
  let c2 := mul (sub (Fr.neg (mul b (sub (mul ax ay) (mul px py)))) (mul nb ay)) notLast
  let c3 := mul b nb
  let c4 := add (mul (sub ax seed.x) lFirst) (mul (sub ax sr.x) lLast)
  let c5 := add (mul (sub ay seed.y) lFirst) (mul (sub ay sr.y) lLast)
  let c6 := add (mul ipa lFirst) (mul (sub ipa 1) lLast)
  [c0, c1, c2, c3, c4, c5, c6]

/-- $\sum_i x_i y_i$ over the zipped lists. -/
def dot (xs ys : List Nat) : Nat := (xs.zip ys).foldl (fun acc (a, c) => add acc (mul a c)) 0

/-- The linearization scalars. -/
def linScalars (alphas : List Nat) (e : Array Nat) (notLast : Nat) : List Nat :=
  let (px, py, b, ax, ay) := (e[0]!, e[1]!, e[3]!, e[5]!, e[6]!)
  let nb := sub 1 b
  let cAccX1 := mul (add (mul b (add (mul ay py) (mul Curve.A (mul ax px)))) nb) notLast
  let cAccY2 := mul (add (mul b (sub (mul ax py) (mul px ay))) nb) notLast
  let a := alphas.toArray
  [mul a[0]! notLast, mul a[1]! cAccX1, mul a[2]! cAccY2]

/-- The KZG pairing check. -/
def kzgOk (g1 : G1.Aff) (g2 tg2 : Pairing.G2) (cl lin : G1.Jac) (p : RingProof)
    (zeta zetaOmega aggY rnd : Nat) : Bool :=
  let accA := G1.addJ (G1.smul g1.toJac (add aggY (mul rnd p.linAtZetaOmega)))
    (G1.negJ (G1.addJ (G1.addJ (G1.smul p.proofZeta.toJac zeta) cl)
      (G1.smul (G1.addJ (G1.smul p.proofZetaOmega.toJac zetaOmega) lin) rnd)))
  let accP := G1.addJ p.proofZeta.toJac (G1.smul p.proofZetaOmega.toJac rnd)
  Pairing.pairingCheck [(accA.toAff, g2), (accP.toAff, tg2)]

theorem combine_eq (pts : List G1.Aff) (ks : List Nat) :
    combine pts ks = (pts.zip ks).foldl (fun acc (p, k) => G1.addJ acc (G1.smul p.toJac k)) G1.Jac.zero := rfl

/-- `ringProofOk`, from the named pieces. -/
theorem ringProofOk_eq (srs : Srs) (dom : Nat) (cx cy csel : G1.Aff) (result : Curve.Aff)
    (p : RingProof) (k : Consts) : ringProofOk srs dom cx cy csel result p k =
    match srs.g2Raw[0]? |>.bind Pairing.G2.decode, srs.g2Raw[1]? |>.bind Pairing.G2.decode, srs.g1[0]? with
    | some g2, some tg2, some g1 =>
      match challengesOf srs g1 k.label cx cy csel result p with
      | (alphas, zeta, nus, rnd) =>
        match domainAt dom zeta with
        | (om, notLast, vanInv, lFirst, lLast) =>
          let qZeta := mul (add (dot alphas (constraintsAt k.seed result p.evals notLast lFirst lLast))
            p.linAtZetaOmega) vanInv
          kzgOk g1 g2 tg2 (combine [cx, cy, csel, p.cBits, p.cIpa, p.cAx, p.cAy, p.cQuot] nus)
            (combine [p.cIpa, p.cAx, p.cAy] (linScalars alphas p.evals notLast)) p zeta (mul zeta om)
            (dot nus (p.evals.toList ++ [qZeta])) rnd
    | _, _, _ => false := by
  unfold ringProofOk
  simp only [Id.run]
  generalize srs.g2Raw[0]?.bind Pairing.G2.decode = A
  generalize srs.g2Raw[1]?.bind Pairing.G2.decode = B
  generalize srs.g1[0]? = C
  cases A with
  | none => rfl
  | some g2 =>
    cases B with
    | none => rfl
    | some tg2 =>
      cases C with
      | none => rfl
      | some g1 =>
        simp only [challengesOf, domainAt, constraintsAt, dot, linScalars, kzgOk]
        rfl

/-- `decodeRingProof`, restated with `Option.bind`. -/
theorem decodeRingProof_eq (bs : List UInt8) : decodeRingProof bs =
    if bs.length = 592 then
      (G1.decompress ((bs.drop 0).take 48)).bind fun cBits =>
      (G1.decompress ((bs.drop 48).take 48)).bind fun cIpa =>
      (G1.decompress ((bs.drop 96).take 48)).bind fun cAx =>
      (G1.decompress ((bs.drop 144).take 48)).bind fun cAy =>
      ((List.range 7).mapM fun k => decodeFr ((bs.drop (192 + 32 * k)).take 32)).bind fun evals =>
      (G1.decompress ((bs.drop 416).take 48)).bind fun cQuot =>
      (decodeFr ((bs.drop 464).take 32)).bind fun lin =>
      (G1.decompress ((bs.drop 496).take 48)).bind fun p1 =>
      (G1.decompress ((bs.drop 544).take 48)).bind fun p2 =>
      some ⟨cBits, cIpa, cAx, cAy, evals.toArray, cQuot, lin, p1, p2⟩
    else none := by
  unfold decodeRingProof
  by_cases h : bs.length = 592
  · simp only [h, bne_self_eq_false, Bool.false_eq_true, ite_false, ite_true]
    rfl
  · have : (bs.length != 592) = true := by simpa using h
    simp only [this, h, ite_true, ite_false]
    rfl

theorem decodeFr_eq (bs : List UInt8) :
    decodeFr bs = if bs.length = 32 ∧ Field.ofLE bs < R then some (Field.ofLE bs) else none := by
  unfold decodeFr
  by_cases h : bs.length = 32 ∧ Field.ofLE bs < R
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true (by simp [h.1, h.2]))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false (by simpa using h))]

theorem mapM_length {α β : Type} (f : α → Option β) (l : List α) (r : List β) (h : l.mapM f = some r) :
    r.length = l.length := by
  induction l generalizing r with
  | nil => simp at h; subst h; rfl
  | cons a l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, _, rs, hrs, rfl⟩ := h
    simp [ih rs hrs]

/-- A decoded ring proof has seven evaluations. -/
theorem decodeRingProof_evals (bs : List UInt8) (rp : RingProof) (h : decodeRingProof bs = some rp) :
    rp.evals.size = 7 := by
  rw [decodeRingProof_eq] at h
  split at h
  · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, _, _, _, _, _, _, _, evals, he, _, _, _, _, _, _, _, _, h⟩ := h
    subst h
    simpa using mapM_length _ _ _ he
  · cases h

theorem nextPow2_pos (m : Nat) : 0 < nextPow2 m := by
  rw [Spec.Ring.nextPow2_eq]
  suffices ∀ k p, 0 < p → 0 < (fun p => if p < m then 2 * p else p)^[k] p from this _ _ (by norm_num)
  intro k
  induction k with
  | zero => intro p hp; exact hp
  | succ k ih => intro p hp; rw [Function.iterate_succ_apply]; apply ih; split <;> omega

/-- `verify081` under `Reading.vectors`, without `let`s or early returns. -/
theorem verify081_eq (srs : Srs) (ringSize : Nat) (root ctx msg proof : List UInt8) :
    verify081 srs ringSize root ctx msg proof .vectors =
    if root.length = 144 ∧ proof.length = 784 then
      Spec.Bandersnatch.optCase (G1.decompress (root.take 48)) fun cx =>
      Spec.Bandersnatch.optCase (G1.decompress ((root.drop 48).take 48)) fun cy =>
      Spec.Bandersnatch.optCase (G1.decompress (root.drop 96)) fun csel =>
      Spec.Bandersnatch.optCase (Bandersnatch.decode (proof.take 32)) fun output =>
      Spec.Bandersnatch.optCase (Bandersnatch.Pedersen.Proof.decode ((proof.drop 32).take 160)) fun ped =>
      Spec.Bandersnatch.optCase (decodeRingProof (proof.drop 192)) fun rp =>
      Spec.Bandersnatch.optCase (Bandersnatch.Thin.hashToCurve ctx .vectors) fun input =>
        if Bandersnatch.Pedersen.verify input output msg ped .vectors = false then false else
        Spec.Bandersnatch.optCase (Curve.decode ((proof.drop 32).take 32)) fun pkCom =>
          if srs.g1.size < domainSize ringSize then false
          else ringProofOk srs (domainSize ringSize) cx cy csel pkCom rp Consts.v081Vectors
    else false := by
  unfold verify081
  simp only [Id.run]
  by_cases hl : root.length = 144 ∧ proof.length = 784
  · have : (root.length != 144 || proof.length != 784) = false := by simp [hl.1, hl.2]
    simp only [hl, ite_true, and_self]
    cases G1.decompress (root.take 48) with
    | none => rfl
    | some cx =>
    cases G1.decompress ((root.drop 48).take 48) with
    | none => rfl
    | some cy =>
    cases G1.decompress (root.drop 96) with
    | none => rfl
    | some csel =>
    cases Bandersnatch.decode (proof.take 32) with
    | none => rfl
    | some output =>
    cases Bandersnatch.Pedersen.Proof.decode ((proof.drop 32).take 160) with
    | none => rfl
    | some ped =>
    cases decodeRingProof (proof.drop 192) with
    | none => rfl
    | some rp =>
    cases Bandersnatch.Thin.hashToCurve ctx .vectors with
    | none => rfl
    | some input =>
    simp only [Spec.Bandersnatch.optCase]
    cases Bandersnatch.Pedersen.verify input output msg ped .vectors
    · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false, Bool.true_eq_false]
      cases Curve.decode ((proof.drop 32).take 32) with
      | none => rfl
      | some pkCom => rfl
  · have : (root.length != 144 || proof.length != 784) = true := by
      by_cases h1 : root.length = 144
      · have h2 : ¬ proof.length = 784 := fun h2 => hl ⟨h1, h2⟩
        simp [h2]
      · simp [h1]
    simp only [this, hl, ite_true, ite_false]
    rfl

/-- With the selector cache precomputed by `Ring.withSelectors`, verification is the same: it reads
    only the SRS's G1 and G2 points. -/
theorem verify081_withSelectors (srs : Srs) (sizes : List Nat) (ringSize : Nat) (root ctx msg proof : List UInt8) :
    verify081 (withSelectors srs sizes) ringSize root ctx msg proof .vectors =
      verify081 srs ringSize root ctx msg proof .vectors := by
  have h1 : (withSelectors srs sizes).g1 = srs.g1 := rfl
  have h2 : (withSelectors srs sizes).g2Raw = srs.g2Raw := rfl
  have hc : challengesOf (withSelectors srs sizes) = challengesOf srs := by
    funext g l cx cy csel r p
    unfold challengesOf
    rw [h2]
  have hr : ∀ dom cx cy csel r p k, ringProofOk (withSelectors srs sizes) dom cx cy csel r p k =
      ringProofOk srs dom cx cy csel r p k := by
    intro dom cx cy csel r p k
    rw [ringProofOk_eq, ringProofOk_eq, h1, h2, hc]
  rw [verify081_eq, verify081_eq, h1]
  simp only [hr]

end Spec.RingVerify
