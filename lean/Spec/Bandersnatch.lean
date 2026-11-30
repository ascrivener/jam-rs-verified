import JamCrypto.ThinVrf
import Spec.CryptoField
import Spec.Sha512

/-! # Characterisation of jam-lean's Bandersnatch constants and helpers

The only facts about `JamCrypto.Bandersnatch` / `JamCrypto.Bandersnatch.Thin` that
`lean/Refines/JamBandersnatch*.lean` and `lean/Refines/JamCryptoField/Fr.lean` use. -/

namespace Spec.Bandersnatch

open JamCrypto JamCrypto.Bandersnatch

theorem q_eq : q = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001 := rfl

theorem r_eq : r = 0x1cfb69d4ca675f520cce760202687600ff8f87007419047174fd06b52876e7e1 := rfl

/-- `Bandersnatch.sqrt` is Tonelli–Shanks with $s = 32$, $t = (q - 1) / 2^{32}$, $z = 7$. -/
theorem sqrt_eq (n : Nat) : sqrt n = Modular.sqrtTS q 32
    12208678567578594777604504606729831043093128246378069236549469339647 7 n := rfl

/-- Bandersnatch's twisted Edwards constants. -/
theorem curve_p : curve.p = q := rfl
theorem curve_a : curve.a = q - 5 := rfl
theorem curve_d : curve.d =
    45022363124591815672509500913686876175488063829319466900776701791074614335719 := rfl

theorem zero_eq : Curve.zero = (⟨0, 1, 1, 0⟩ : Point) := rfl
theorem invalid_eq : Curve.invalid = (⟨0, 0, 0, 0⟩ : Point) := rfl

/-- `Curve.add` on Bandersnatch (`add-2008-hwcd`), restated. -/
theorem add_eq (P Q : Point) : curve.add P Q =
    (let A := P.X * Q.X % q
     let B := P.Y * Q.Y % q
     let C := curve.d * (P.T * Q.T % q) % q
     let D := P.Z * Q.Z % q
     let Ee := Modular.subMod ((P.X + P.Y) * (Q.X + Q.Y) % q) ((A + B) % q) q
     let F := Modular.subMod D C q
     let G := (D + C) % q
     let H := Modular.subMod B (curve.a * A % q) q
     let Z3 := F * G % q
     if Z3 == 0 then (⟨0, 0, 0, 0⟩ : Point) else ⟨Ee * F % q, G * H % q, Z3, Ee * H % q⟩) := rfl

theorem neg_eq (P : Point) : curve.neg P = ⟨Modular.subMod 0 P.X q, P.Y, P.Z, Modular.subMod 0 P.T q⟩ := rfl

theorem sub_eq (P Q : Point) : curve.sub P Q = curve.add P (curve.neg Q) := rfl

theorem valid_eq (P : Point) : curve.valid P = (P.Z % q != 0) := rfl

theorem eq_eq (P Q : Point) : curve.eq P Q =
    (curve.valid P && curve.valid Q && P.X * Q.Z % q == Q.X * P.Z % q &&
      P.Y * Q.Z % q == Q.Y * P.Z % q) := rfl

theorem isZero_eq (P : Point) : curve.isZero P = curve.eq P Curve.zero := rfl

theorem toAffine_eq (P : Point) : curve.toAffine P =
    (P.X * Modular.invMod P.Z q % q, P.Y * Modular.invMod P.Z q % q) := rfl

theorem ofAffine_eq (x y : Nat) : curve.ofAffine x y = ⟨x % q, y % q, 1, x * y % q⟩ := rfl

/-! ## Scalar multiplication -/

theorem forIn_ite_idx {σ : Type} (l : List Nat) (c : Nat → Bool) (f g : Nat → σ → σ) (init : σ) :
    (forIn (m := Id) l init (fun j s => if c j = true then pure (ForInStep.yield (f j s))
      else pure (ForInStep.yield (g j s)))) =
      pure (l.foldl (fun s j => if c j = true then f j s else g j s) init) := by
  induction l generalizing init with
  | nil => rfl
  | cons x l ih =>
    rw [List.forIn_cons]
    by_cases h : c x = true
    · simp only [h, ↓reduceIte]
      show (forIn (m := Id) l (f x init) _) = _
      rw [ih]; simp [h]
    · simp only [h, ↓reduceIte, Bool.false_eq_true]
      show (forIn (m := Id) l (g x init) _) = _
      rw [ih]; simp [h]

/-- One double-and-add step for bit `b` of `k`. -/
def smulStep (k : Nat) (P R : Point) (b : Nat) : Point :=
  if k.testBit b then curve.add (curve.add R R) P else curve.add R R

/-- Double-and-add over the bits `bits` (most significant first), from `R`. -/
def smulBits (k : Nat) (P : Point) (bits : List Nat) (R : Point) : Point :=
  bits.foldl (smulStep k P) R

theorem range'_map_rev (n : Nat) : (List.range' 0 n).map (fun j => n - 1 - j) = (List.range n).reverse := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp at h1; simp [List.getElem_reverse]

/-- jam-lean's `smul`: double-and-add over bits $\lfloor \log_2 k \rfloor, \ldots, 0$ from the
    neutral element. -/
theorem smul_eq (k : Nat) (P : Point) :
    curve.smul k P = smulBits k P (List.range (k.log2 + 1)).reverse Curve.zero := by
  unfold Curve.smul
  simp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', forIn_ite_idx]
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rw [← range'_map_rev, smulBits, List.foldl_map]
  show _ = List.foldl (fun R j => smulStep k P R (k.log2 + 1 - 1 - j)) _ _
  rfl

theorem add_zero_zero : curve.add Curve.zero Curve.zero = Curve.zero := by
  rw [add_eq]; simp [Curve.zero, curve_d, curve_a, q_eq, Modular.subMod]

/-- Leading zero bits do not change the result: for $k < 2^m$, double-and-add over bits
    $m - 1, \ldots, 0$ from the neutral element is `smul k P`. -/
theorem smul_pad (k : Nat) (P : Point) (m : Nat) (hk : k < 2 ^ m) :
    smulBits k P (List.range m).reverse Curve.zero = curve.smul k P := by
  rw [smul_eq]
  have hn : k.log2 + 1 ≤ m ∨ k = 0 := by
    rcases Nat.eq_zero_or_pos k with h | h
    · right; exact h
    · left; have := (Nat.log2_lt (by omega)).mpr hk; omega
  -- the bits above the top one are 0, so those steps keep the neutral element
  have hzero : ∀ (l : List Nat), (∀ b ∈ l, k.testBit b = false) →
      smulBits k P l Curve.zero = Curve.zero := by
    intro l hl
    induction l with
    | nil => rfl
    | cons b l ih =>
      simp only [smulBits, List.foldl_cons, smulStep, hl b (by simp), Bool.false_eq_true, ↓reduceIte,
        add_zero_zero]
      exact ih (fun b' hb' => hl b' (by simp [hb']))
  rcases hn with hn | hk0
  · obtain ⟨d, hd⟩ : ∃ d, m = k.log2 + 1 + d := ⟨m - (k.log2 + 1), by omega⟩
    subst hd
    rw [List.range_add, List.reverse_append, smulBits, List.foldl_append, ← smulBits, ← smulBits]
    rw [hzero]
    intro b hb
    simp only [List.mem_reverse, List.mem_map, List.mem_range] at hb
    obtain ⟨b', _, rfl⟩ := hb
    apply Nat.testBit_lt_two_pow
    calc k < 2 ^ (k.log2 + 1) := Nat.lt_log2_self
      _ ≤ 2 ^ (k.log2 + 1 + b') := Nat.pow_le_pow_right (by norm_num) (by omega)
  · subst hk0
    rw [hzero _ (by intro b _; simp), hzero _ (by intro b _; simp)]

/-! ## Octet strings and point encodings -/

theorem leToNat_nil : Modular.leToNat [] = 0 := rfl
theorem leToNat_cons (b : UInt8) (l : List UInt8) :
    Modular.leToNat (b :: l) = b.toNat + 256 * Modular.leToNat l := rfl

theorem beToNat_eq (l : List UInt8) : Modular.beToNat l = l.foldl (fun acc b => 256 * acc + b.toNat) 0 := rfl

theorem natToLE_zero (x : Nat) : Modular.natToLE 0 x = [] := rfl

theorem natToLE_succ (n x : Nat) :
    Modular.natToLE (n + 1) x = UInt8.ofNat (x % 256) :: Modular.natToLE n (x / 256) := by
  unfold Modular.natToLE
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp
  · apply List.map_congr_left; intro i _
    simp only [Function.comp, pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm 256]

theorem slice_eq (bs : List UInt8) (i n : Nat) : Modular.slice bs i n = (bs.drop i).take n := rfl

theorem encode_eq (P : Point) : encode P =
    Modular.natToLE 32 ((curve.toAffine P).2 + (if (curve.toAffine P).1 > (q - 1) / 2 then 2 ^ 255 else 0)) := rfl

set_option exponentiation.threshold 8 in
/-- `decodeOnCurve`, restated with `Option.bind` (`n` = the little-endian value of the octets). -/
theorem decodeOnCurve_eq (bs : List UInt8) : decodeOnCurve bs =
    ((if (bs.length == 32) = true then some () else none).bind fun _ =>
      (if Modular.leToNat bs % 2 ^ 255 < q then some () else none).bind fun _ =>
        (if (Modular.subMod curve.a
              (curve.d * (Modular.leToNat bs % 2 ^ 255 * (Modular.leToNat bs % 2 ^ 255) % q) % q) q != 0) = true
          then some () else none).bind fun _ =>
          (sqrt (Modular.subMod 1 (Modular.leToNat bs % 2 ^ 255 * (Modular.leToNat bs % 2 ^ 255) % q) q *
              Modular.invMod (Modular.subMod curve.a
                (curve.d * (Modular.leToNat bs % 2 ^ 255 * (Modular.leToNat bs % 2 ^ 255) % q) % q) q) q % q)).bind
            fun x => some (curve.ofAffine
              (if (Modular.leToNat bs / 2 ^ 255 == 1) = true then max x (Modular.subMod 0 x q)
                else min x (Modular.subMod 0 x q)) (Modular.leToNat bs % 2 ^ 255))) := by
  unfold decodeOnCurve
  simp only [guard, bind]
  rfl

theorem inSubgroup_eq (P : Point) : inSubgroup P = curve.eq (curve.smul (r - 1) P) (curve.neg P) := rfl

/-- `decode`: `decodeOnCurve`, then the subgroup check. -/
theorem decode_eq (bs : List UInt8) : decode bs =
    (decodeOnCurve bs).bind fun P => (if inSubgroup P = true then some () else none).bind fun _ => some P := by
  unfold decode
  simp only [guard, bind]
  rfl

/-! ## Thin VRF transcript -/

theorem suiteId_eq : Thin.suiteId = [66, 97, 110, 100, 101, 114, 115, 110, 97, 116, 99, 104, 45, 83, 72,
    65, 53, 49, 50, 45, 69, 76, 76, 50, 45, 118, 49] := by unfold Thin.suiteId; decide +kernel

theorem enc64_eq (n : Nat) : Thin.enc64 n = Modular.natToLE 8 n := rfl

theorem absorb_eq (t : Thin.Transcript) (d : List UInt8) : t.absorb d = ⟨t.absorbed ++ d⟩ := rfl

theorem new_eq : Thin.Transcript.new = ⟨[]⟩ := rfl

/-- The first `n` octets squeezed: counter-mode SHA-512 from the seed. -/
theorem squeeze_eq (t : Thin.Transcript) (n : Nat) : t.squeeze n =
    ((List.range ((n + 63) / 64)).flatMap fun i =>
      JAM.Sha512.hash (JAM.Sha512.hash (Thin.suiteId ++ t.absorbed) ++ Modular.natToLE 8 i)).take n := rfl

/-! ## Hash to curve -/

theorem dst_eq : Thin.dst = Thin.suiteId ++ [96] := rfl

/-- `expandMessage` for hash_to_curve (96 octets, `Reading.vectors`): two SHA-512 blocks. -/
theorem expandMessage_eq (msg : List UInt8) : Thin.expandMessage msg .vectors =
    (let dstP := Thin.dst ++ [UInt8.ofNat Thin.dst.length]
     let b0 := JAM.Sha512.hash (List.replicate 48 0 ++ msg ++ [UInt8.ofNat (96 / 256), UInt8.ofNat 96, 0] ++ dstP)
     let b1 := JAM.Sha512.hash (b0 ++ [1] ++ dstP)
     let b2 := JAM.Sha512.hash ((b0.zip b1).map (fun (u, v) => u ^^^ v) ++ [UInt8.ofNat 2] ++ dstP)
     (b1 ++ b2).take 96) := by
  unfold Thin.expandMessage Thin.expandMessageXmd
  simp only [Id.run, Thin.zPadLen]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  rfl

theorem montB_eq : montB = 25465760566081946422412445027709227188579564747101592991722834452325077642517 := rfl
theorem montAoverB_eq : montAoverB = 22511181562295907836254750456843438087744031914659733450388350895537307167857 := rfl
theorem oneOverB2_eq : oneOverB2 = 35484827650731063748396669747216844996598387089274032563585525486049249153249 := rfl

/-! `elligator2` without `let`s: small named steps, with its square root, Euler test and inverse
as parameters. (`let`-heavy goals make the kernel's checks blow up.) -/

/-- $1 + Z u^2$ with $Z = 5$. -/
def ell2Den (u : Nat) : Nat := (1 + 5 * (u * u % q)) % q
/-- $x_1 = -j / (1 + Z u^2)$ (with $1/0$ read as $1/1$). -/
def ell2X1 (inv : Nat → Nat) (u : Nat) : Nat :=
  Modular.subMod 0 (montAoverB * inv (if ell2Den u == 0 then 1 else ell2Den u) % q) q
/-- $g(x) = x^3 + j x^2 + x / B^2$. -/
def ell2G (x : Nat) : Nat := (x * x % q * x + montAoverB * (x * x % q) + x * oneOverB2) % q
/-- Whether $g(x_1)$ is a square. -/
def ell2Odd (isSq : Nat → Bool) (inv : Nat → Nat) (u : Nat) : Bool := isSq (ell2G (ell2X1 inv u))
/-- $x$: $x_1$ if $g(x_1)$ is a square, else $x_2 = -x_1 - j$. -/
def ell2X (isSq : Nat → Bool) (inv : Nat → Nat) (u : Nat) : Nat :=
  if ell2Odd isSq inv u then ell2X1 inv u else Modular.subMod (Modular.subMod 0 (ell2X1 inv u) q) montAoverB q
/-- The sign rule for $y$. -/
def ell2Y (odd : Bool) (y0 : Nat) : Nat := if (y0 % 2 == 1) != odd then Modular.subMod 0 y0 q else y0
/-- The rational map to the Edwards curve for $s = x B$, $t = y B$. -/
def ell2Pt (inv : Nat → Nat) (s t : Nat) : Option Point :=
  if (s + 1) % q * t % q == 0 then some (curve.ofAffine 0 1)
  else some (curve.ofAffine (inv ((s + 1) % q * t % q) * ((s + 1) % q) % q * s % q)
    (inv ((s + 1) % q * t % q) * t % q * Modular.subMod s 1 q % q))
/-- Elligator 2, from the steps above. -/
def ell2With (sq : Nat → Option Nat) (isSq : Nat → Bool) (inv : Nat → Nat) (u : Nat) : Option Point :=
  (sq (ell2G (ell2X isSq inv u))).bind fun y0 =>
    ell2Pt inv (ell2X isSq inv u * montB % q) (ell2Y (ell2Odd isSq inv u) y0 * montB % q)

/-- jam-lean's `elligator2` is `ell2With` at its own square root, Euler test and inverse. -/
theorem elligator2_eq (u : Nat) : elligator2 u =
    ell2With sqrt (fun v => Modular.isSquare v q) (fun v => Modular.invMod v q) u := by
  unfold elligator2 ell2With ell2Pt ell2Y ell2X ell2Odd ell2G ell2X1 ell2Den
  simp only [bind, pure]

/-- `hashToCurve` (`Reading.vectors`), restated with `Option.bind`. -/
theorem hashToCurve_eq (data : List UInt8) : Thin.hashToCurve data .vectors =
    (elligator2 (Modular.beToNat ((Thin.expandMessage data .vectors).take 48) % q)).bind fun P0 =>
      (elligator2 (Modular.beToNat ((Thin.expandMessage data .vectors).drop 48) % q)).bind fun P1 =>
        (if curve.valid (curve.smul 4 (curve.add P0 P1)) = true then some () else none).bind fun _ =>
          some (curve.smul 4 (curve.add P0 P1)) := by
  unfold Thin.hashToCurve
  simp only [bind, pure, guard]
  rfl

/-! ## Thin VRF -/

theorem G_eq : G = ⟨18886178867200960497001835917649091219057080094937609519140440539760939937304,
    19188667384257783945677642223292697773471335439753913231509108946878080696678, 1,
    18886178867200960497001835917649091219057080094937609519140440539760939937304 *
    19188667384257783945677642223292697773471335439753913231509108946878080696678 % q⟩ := by
  unfold G; rw [ofAffine_eq]; rfl

/-- The absorbed octets of `vrfTranscript Y I O ad`. -/
def thinT (Y I O : Point) (ad : List UInt8) : List UInt8 :=
  [Thin.tagThinVrf] ++ Thin.enc64 2 ++ encode G ++ encode Y ++ encode I ++ encode O ++
    Thin.enc64 ad.length ++ ad

/-- The delinearization scalar $z$ of the absorbed octets `t`. -/
def thinZ (t : List UInt8) : Nat :=
  Thin.decScalarMod ((Thin.Transcript.mk (t ++ [Thin.tagDelinearize])).squeeze Thin.challengeLen)

/-- $\text{challenge}([R], T)$ of the absorbed octets `t`. -/
def thinC (R : Point) (t : List UInt8) : Nat :=
  Thin.decScalarMod ((Thin.Transcript.mk (t ++ ([Thin.tagChallenge] ++ encode R))).squeeze Thin.challengeLen)

/-- The final check $s \cdot I_m = R + c \cdot O_m$ (both sides valid). -/
def thinEq (lhs rhs : Point) : Bool := curve.valid lhs && curve.valid rhs && curve.eq lhs rhs

/-- The proof equation of a Thin VRF signature, given its parts and the transcript octets `t`. -/
def thinCheck (Y I O R : Point) (s : Nat) (t : List UInt8) : Bool :=
  thinEq (curve.smul s (curve.add G (curve.smul (thinZ t) I)))
    (curve.add R (curve.smul (thinC R t) (curve.add Y (curve.smul (thinZ t) O))))

/-- `false` on `none`, else the continuation. -/
def optCase {α : Type} (o : Option α) (k : α → Bool) : Bool :=
  match o with
  | none => false
  | some a => k a

theorem vrfTranscript_eq (Y I O : Point) (ad : List UInt8) : Thin.vrfTranscript Y I O ad =
    (⟨thinT Y I O ad⟩, curve.add G (curve.smul (thinZ (thinT Y I O ad)) I),
      curve.add Y (curve.smul (thinZ (thinT Y I O ad)) O)) := rfl

theorem challenge_eq (R : Point) (t : List UInt8) : Thin.challenge R ⟨t⟩ = thinC R t := rfl

/-- `Thin.verify` under `Reading.vectors`, without `let`s or early returns. -/
theorem verify_eq (key ctx msg sig : List UInt8) : Thin.verify key ctx msg sig .vectors =
    if key.length = 32 then
      optCase (decode key) fun Y => optCase (Thin.thinDecode sig) fun d =>
        optCase (Thin.hashToCurve ctx .vectors) fun I =>
          if (curve.isZero Y || curve.isZero I || curve.isZero d.1) = true then false
          else thinCheck Y I d.1 d.2.1 d.2.2 (thinT Y I d.1 msg)
    else false := by
  unfold Thin.verify
  simp only [Id.run]
  by_cases hk : key.length = 32
  · simp only [hk, bne_self_eq_false, Bool.false_eq_true, ite_false, ite_true]
    cases decode key with
    | none => rfl
    | some Y =>
      cases Thin.thinDecode sig with
      | none => rfl
      | some d =>
        obtain ⟨O, R, s⟩ := d
        cases Thin.hashToCurve ctx .vectors with
        | none => rfl
        | some I =>
          by_cases hz : (curve.isZero Y || curve.isZero I || curve.isZero O) = true
          · simp only [optCase, hz, ite_true]; rfl
          · simp only [optCase, hz, Bool.false_eq_true, ite_false]
            rfl
  · have : (key.length != 32) = true := by simpa using hk
    simp only [this, hk, ite_true, ite_false]; rfl

/-- `thinDecode`, restated with `Option.bind`. -/
theorem thinDecode_eq (sig : List UInt8) : Thin.thinDecode sig =
    (if (sig.length == 96) = true then some () else none).bind fun _ =>
      (decode (sig.take 32)).bind fun O => (decode (Modular.slice sig 32 32)).bind fun R =>
        (if Modular.leToNat (Modular.slice sig 64 32) < r then some () else none).bind fun _ =>
          some (O, R, Modular.leToNat (Modular.slice sig 64 32)) := by
  unfold Thin.thinDecode
  simp only [guard, bind]
  rfl

theorem output_eq (O : Point) : Thin.output O 32 = (Thin.Transcript.mk ([Thin.tagPointToHash] ++ encode O)).squeeze 32 := rfl

/-- `vrfOutput` with `Option.elim`. -/
theorem vrfOutput_eq (sig : List UInt8) : Thin.vrfOutput sig =
    match decodeOnCurve (sig.take 32) with
    | some O => (Thin.Transcript.mk ([Thin.tagPointToHash] ++ encode O)).squeeze 32
    | none => (Thin.Transcript.mk ([Thin.tagPointToHash] ++ sig.take 32)).squeeze 32 := rfl

/-- A squeeze returns exactly `n` octets. -/
theorem squeeze_length (t : Thin.Transcript) (n : Nat) : (t.squeeze n).length = n := by
  rw [squeeze_eq, List.length_take, Spec.Sha512.flatMap_length_const _ _ 64 (fun _ => Spec.Sha512.hash_length _)]
  simp only [List.length_range]
  omega

theorem tags_eq : Thin.tagThinVrf = 1 ∧ Thin.tagDelinearize = 0x30 ∧ Thin.tagChallenge = 0x40 ∧
    Thin.tagPointToHash = 0x20 ∧ Thin.challengeLen = 16 := ⟨rfl, rfl, rfl, rfl, rfl⟩

end Spec.Bandersnatch
