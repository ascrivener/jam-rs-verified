import JamCrypto.Ed25519
import JAM.Model
import Spec.CryptoField

/-! # Characterisation of jam-lean's Ed25519 (`JamCrypto.Ed25519`)

The only facts about `JamCrypto.Ed25519`, `JamCrypto.Curve` on `Ed25519.curve` and `JAM.crypto`'s
`edVerify` that `lean/Refines/JamEd25519/*.lean` use. Each is stated once here; the refinement
proofs never unfold jam-lean's definitions. -/

namespace Spec.Ed25519

open JamCrypto JamCrypto.Ed25519

theorem p_eq : p = 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffed := by
  unfold p; norm_num

theorem L_eq : L = 0x1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ed := by
  unfold L; norm_num

theorem curve_p : curve.p = p := rfl
theorem curve_a : curve.a = p - 1 := rfl

/-- $a^e \bmod m$ by structural recursion on a bound on the bit length of $e$, so that the kernel
    evaluates it (jam-lean's `powMod` loops over `Nat.log2`, which it does not). Used only to
    compute the constants below. -/
def powModFuel : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => 1 % m
  | f + 1, a, e, m => (if e % 2 = 1 then a else 1) * powModFuel f (a * a % m) (e / 2) m % m

theorem powModFuel_eq (f a e m : Nat) (h : e < 2 ^ f) : powModFuel f a e m = a ^ e % m := by
  induction f generalizing a e with
  | zero => simp at h; subst h; simp [powModFuel]
  | succ f ih =>
    rw [powModFuel, ih _ _ (by rw [pow_succ] at h; omega)]
    conv_rhs => rw [← Nat.div_add_mod e 2]
    rw [pow_add, pow_mul, ← Nat.pow_mod]
    rcases Nat.mod_two_eq_zero_or_one e with h2 | h2 <;>
      simp [h2, Nat.mul_mod, Nat.pow_mod, sq, Nat.mul_comm]

theorem d_eq : d = 0x52036cee2b6ffe738cc740797779e89800700a4d4141d8ab75eb4dca135978a3 := by
  unfold d
  rw [Spec.CryptoField.invMod_eq, ← powModFuel_eq 256 _ _ _ (by rw [p_eq]; norm_num), Modular.subMod,
    p_eq]
  decide +kernel

theorem curve_d : curve.d = 0x52036cee2b6ffe738cc740797779e89800700a4d4141d8ab75eb4dca135978a3 := d_eq

theorem sqrtM1_eq : sqrtM1 = 0x2b8324804fc1df0b2b4d00993dfbd7a72f431806ad2fe478c4ee1b274a0ea0b0 := by
  unfold sqrtM1
  rw [Spec.CryptoField.powMod_eq, ← powModFuel_eq 256 _ _ _ (by rw [p_eq]; norm_num), p_eq]
  decide +kernel

theorem B_eq : B = ⟨15112221349535400772501151409588531511454012693041857206046113283949847762202,
    46316835694926478169428394003475163141307993866256225615783033603165251855960, 1,
    15112221349535400772501151409588531511454012693041857206046113283949847762202 *
      46316835694926478169428394003475163141307993866256225615783033603165251855960 % p⟩ := by
  unfold B Curve.ofAffine; rw [curve_p, p_eq]

/-! ## The curve operations on `Ed25519.curve` -/

theorem add_eq (P Q : Point) : curve.add P Q =
    (let A := P.X * Q.X % p
     let B := P.Y * Q.Y % p
     let C := curve.d * (P.T * Q.T % p) % p
     let D := P.Z * Q.Z % p
     let Ee := Modular.subMod ((P.X + P.Y) * (Q.X + Q.Y) % p) ((A + B) % p) p
     let F := Modular.subMod D C p
     let G := (D + C) % p
     let H := Modular.subMod B (curve.a * A % p) p
     let Z3 := F * G % p
     if Z3 == 0 then (⟨0, 0, 0, 0⟩ : Point) else ⟨Ee * F % p, G * H % p, Z3, Ee * H % p⟩) := rfl

theorem neg_eq (P : Point) : curve.neg P = ⟨Modular.subMod 0 P.X p, P.Y, P.Z, Modular.subMod 0 P.T p⟩ := rfl

theorem sub_eq (P Q : Point) : curve.sub P Q = curve.add P (curve.neg Q) := rfl

theorem valid_eq (P : Point) : curve.valid P = (P.Z % p != 0) := rfl

theorem eq_eq (P Q : Point) : curve.eq P Q =
    (curve.valid P && curve.valid Q && P.X * Q.Z % p == Q.X * P.Z % p &&
      P.Y * Q.Z % p == Q.Y * P.Z % p) := rfl

theorem isZero_eq (P : Point) : curve.isZero P = curve.eq P Curve.zero := rfl

theorem ofAffine_eq (x y : Nat) : curve.ofAffine x y = ⟨x % p, y % p, 1, x * y % p⟩ := rfl

theorem zero_eq : Curve.zero = (⟨0, 1, 1, 0⟩ : Point) := rfl

/-! ## Scalar multiplication (for any curve whose `zero + zero = zero`) -/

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
def smulStep (E : Curve) (k : Nat) (P R : Point) (b : Nat) : Point :=
  if k.testBit b then E.add (E.add R R) P else E.add R R

/-- Double-and-add over the bits `bits` (most significant first), from `R`. -/
def smulBits (E : Curve) (k : Nat) (P : Point) (bits : List Nat) (R : Point) : Point :=
  bits.foldl (smulStep E k P) R

theorem range'_map_rev (n : Nat) : (List.range' 0 n).map (fun j => n - 1 - j) = (List.range n).reverse := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp at h1; simp [List.getElem_reverse]

theorem smul_eq (E : Curve) (k : Nat) (P : Point) :
    E.smul k P = smulBits E k P (List.range (k.log2 + 1)).reverse Curve.zero := by
  unfold Curve.smul
  simp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', forIn_ite_idx]
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rw [← range'_map_rev, smulBits, List.foldl_map]
  show _ = List.foldl (fun R j => smulStep E k P R (k.log2 + 1 - 1 - j)) _ _
  rfl

theorem add_zero_zero : curve.add Curve.zero Curve.zero = Curve.zero := by
  rw [add_eq]; simp [Curve.zero, curve_d, curve_a, p_eq, Modular.subMod]

/-- Leading zero bits do not change the result: for $k < 2^m$, double-and-add over bits
    $m - 1, \ldots, 0$ from the neutral element is `E.smul k P`. -/
theorem smul_pad (E : Curve) (hz : E.add Curve.zero Curve.zero = Curve.zero)
    (k : Nat) (P : Point) (m : Nat) (hk : k < 2 ^ m) :
    smulBits E k P (List.range m).reverse Curve.zero = E.smul k P := by
  rw [smul_eq]
  have hn : k.log2 + 1 ≤ m ∨ k = 0 := by
    rcases Nat.eq_zero_or_pos k with h | h
    · right; exact h
    · left; have := (Nat.log2_lt (by omega)).mpr hk; omega
  have hzero : ∀ (l : List Nat), (∀ b ∈ l, k.testBit b = false) →
      smulBits E k P l Curve.zero = Curve.zero := by
    intro l hl
    induction l with
    | nil => rfl
    | cons b l ih =>
      simp only [smulBits, List.foldl_cons, smulStep, hl b (by simp), Bool.false_eq_true, ↓reduceIte, hz]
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

/-! ## Octet strings -/

theorem leToNat_nil : Modular.leToNat [] = 0 := rfl
theorem leToNat_cons (b : UInt8) (l : List UInt8) :
    Modular.leToNat (b :: l) = b.toNat + 256 * Modular.leToNat l := rfl

/-! ## Decoding and verification under ZIP 215 -/

/-- `decode zip215`, restated with `Option.bind`: no canonicity checks (`n` = the little-endian
    value of the octets, $y = (n \bmod 2^{255}) \bmod p$, sign = $\lfloor n / 2^{255} \rfloor$). -/
theorem decode_eq (bs : List UInt8) : decode zip215 bs =
    ((if (bs.length == 32) = true then some () else none).bind fun _ =>
      let n := Modular.leToNat bs
      let y := n % 2 ^ 255 % p
      let y2 := y * y % p
      let w := Modular.subMod y2 1 p * Modular.invMod ((d * y2 + 1) % p) p % p
      let x0 := Modular.powMod w ((p + 3) / 8) p
      (if x0 * x0 % p == w then some x0
        else if x0 * x0 % p == Modular.subMod 0 w p then some (x0 * sqrtM1 % p) else none).bind
        fun x => some (curve.ofAffine (if x % 2 != n / 2 ^ 255 then Modular.subMod 0 x p else x) y)) := by
  unfold decode
  simp only [guard, bind, zip215, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  congr 1; funext _
  split <;> (try split) <;> rfl

/-- `verify` (= `verifyWith zip215`), restated: the length checks, $S < L$, both decodings, then
    the cofactored equation. -/
theorem verify_eq (key msg sig : List UInt8) : verify key msg sig =
    (if key.length != 32 || sig.length != 64 then false
     else if Modular.leToNat (sig.drop 32) ≥ L then false
     else match decode zip215 key with
       | none => false
       | some A => match decode zip215 (sig.take 32) with
         | none => false
         | some R =>
           curve.isZero (curve.smul 8 (curve.sub (curve.sub (curve.smul (Modular.leToNat (sig.drop 32)) B) R)
             (curve.smul (Modular.leToNat (JAM.Sha512.hash (sig.take 32 ++ key ++ msg)) % L) A)))) := by
  unfold verify verifyWith
  simp only [Id.run]
  split
  · rfl
  · split
    · rfl
    · rcases decode zip215 key with _ | A
      · rfl
      · rcases decode zip215 (sig.take 32) with _ | R
        · rfl
        · simp [zip215]; rfl

/-- jam-lean's closed model verifies Ed25519 signatures with `verify` (ZIP 215). -/
theorem crypto_edVerify (srs : JamCrypto.Ring.Srs) : (JAM.crypto srs).edVerify = verify := rfl

end Spec.Ed25519
