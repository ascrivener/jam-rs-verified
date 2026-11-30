import JamCrypto.Bls12381Pairing
import Spec.CryptoField

/-! # Characterisation of jam-lean's BLS12-381 fields (`JamCrypto.Field`, `JamCrypto.Fq`)

The refinement proofs use jam-lean's BLS12-381 arithmetic only through these lemmas. `invMod_eq`
restates `Field.invMod` (the extended Euclidean algorithm with fuel) as an iterate of one step. -/

namespace Spec.Bls12381

open JamCrypto

/-- One step of `Field.invMod`'s loop on $(r_0, r_1, s_0, s_1)$: a Euclidean step if $r_1 \ne 0$. -/
def eStep (st : Nat × Nat × Int × Int) : Nat × Nat × Int × Int :=
  if st.2.1 != 0 then
    (st.2.1, st.1 - st.1 / st.2.1 * st.2.1, st.2.2.2, st.2.2.1 - ((st.1 / st.2.1 : Nat) : Int) * st.2.2.2)
  else st

/-- `Field.invMod` as an iterate: `2 log2 m + 4` steps from $(m, a \bmod m, 0, 1)$, then
    $s_0 \bmod m$; 0 for $a \equiv 0$. -/
theorem invMod_eq (a m : Nat) : Field.invMod a m =
    if a % m == 0 then 0
    else ((eStep^[2 * m.log2 + 4] (m, a % m, 0, 1)).2.2.1 % (m : Int)).toNat := by
  unfold Field.invMod
  simp only [Id.run]
  by_cases h : a % m == 0
  · simp [h]; rfl
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    rw [Spec.CryptoField.forIn_ite_iterate]
    simp only [List.length_range', Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
    have hfun : (fun (s : Nat × Nat × Int × Int) => if (s.2.1 != 0) = true then
        (s.2.1, s.1 - s.1 / s.2.1 * s.2.1, s.2.2.2, s.2.2.1 - ((s.1 / s.2.1 : Nat) : Int) * s.2.2.2)
        else (s.1, s.2.1, s.2.2.1, s.2.2.2)) = eStep := by
      funext s; unfold eStep; split <;> rfl
    rw [hfun]; rfl

/-! ## $\mathbb{F}_q$ and $\mathbb{F}_r$ of BLS12-381 -/

theorem P_eq : Fq.P =
    0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab := rfl

theorem R_eq : Fr.R = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001 := rfl

theorem add_eq (x y : Nat) (hx : x < Fq.P) (hy : y < Fq.P) : Fq.add x y = (x + y) % Fq.P := by
  unfold Fq.add
  by_cases h : x + y ≥ Fq.P
  · simp only [h, ↓reduceIte]
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
  · simp only [h, ↓reduceIte]; rw [Nat.mod_eq_of_lt (by omega)]

theorem sub_eq (x y : Nat) (hx : x < Fq.P) (hy : y < Fq.P) :
    Fq.sub x y = Modular.subMod x y Fq.P := by
  unfold Fq.sub; rw [Spec.CryptoField.subMod_eq, Nat.mod_eq_of_lt hy]
  by_cases h : x ≥ y
  · simp only [h, ↓reduceIte]
    rw [show x + Fq.P - y = (x - y) + Fq.P by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · simp only [h, ↓reduceIte]; rw [Nat.mod_eq_of_lt (by omega)]

theorem neg_eq (x : Nat) (hx : x < Fq.P) : Fq.neg x = Modular.subMod 0 x Fq.P := by
  unfold Fq.neg; rw [Spec.CryptoField.subMod_eq, Nat.mod_eq_of_lt hx]
  by_cases h : x = 0
  · subst h; simp
  · have : (x == 0) = false := by simp [h]
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem mul_eq (x y : Nat) : Fq.mul x y = x * y % Fq.P := rfl
theorem sq_eq (x : Nat) : Fq.sq x = x * x % Fq.P := rfl
theorem inv_eq (x : Nat) : Fq.inv x = Field.invMod x Fq.P := rfl
theorem fr_inv_eq (x : Nat) : Fr.inv x = Field.invMod x Fr.R := rfl

/-! ## The tower $\mathbb{F}_{q^2}$, $\mathbb{F}_{q^6}$, $\mathbb{F}_{q^{12}}$ (`JamCrypto.Pairing`), without `let`s -/

section Tower
open JamCrypto.Pairing

theorem fq2_zero_eq : Fq2.zero = ⟨0, 0⟩ := rfl
theorem fq2_one_eq : Fq2.one = ⟨1, 0⟩ := rfl
theorem fq2_add_eq (x y : Fq2) : x.add y = ⟨Fq.add x.a y.a, Fq.add x.b y.b⟩ := rfl
theorem fq2_sub_eq (x y : Fq2) : x.sub y = ⟨Fq.sub x.a y.a, Fq.sub x.b y.b⟩ := rfl
theorem fq2_neg_eq (x : Fq2) : x.neg = ⟨Fq.neg x.a, Fq.neg x.b⟩ := rfl
theorem fq2_mul_eq (x y : Fq2) : x.mul y =
    ⟨Fq.sub (Fq.mul x.a y.a) (Fq.mul x.b y.b),
     Fq.sub (Fq.sub (Fq.mul (Fq.add x.a x.b) (Fq.add y.a y.b)) (Fq.mul x.a y.a)) (Fq.mul x.b y.b)⟩ := rfl
theorem fq2_sq_eq (x : Fq2) : x.sq = ⟨Fq.mul (Fq.add x.a x.b) (Fq.sub x.a x.b), Fq.mul (Fq.add x.a x.a) x.b⟩ := rfl
theorem fq2_scale_eq (x : Fq2) (k : Nat) : x.scale k = ⟨Fq.mul x.a k, Fq.mul x.b k⟩ := rfl
theorem fq2_mulXi_eq (x : Fq2) : x.mulXi = ⟨Fq.sub x.a x.b, Fq.add x.a x.b⟩ := rfl
theorem fq2_inv_eq (x : Fq2) : x.inv =
    ⟨Fq.mul x.a (Fq.inv (Fq.add (Fq.sq x.a) (Fq.sq x.b))),
     Fq.neg (Fq.mul x.b (Fq.inv (Fq.add (Fq.sq x.a) (Fq.sq x.b))))⟩ := rfl
theorem fq2_isZero_eq (x : Fq2) : x.isZero = (x.a == 0 && x.b == 0) := rfl
theorem fq2_conj_eq (x : Fq2) : x.conj = ⟨x.a, Fq.neg x.b⟩ := rfl
theorem fq2_beq_eq (x y : Fq2) : (x == y) = (x.a == y.a && x.b == y.b) := rfl

theorem fq6_zero_eq : Fq6.zero = ⟨Fq2.zero, Fq2.zero, Fq2.zero⟩ := rfl
theorem fq6_one_eq : Fq6.one = ⟨Fq2.one, Fq2.zero, Fq2.zero⟩ := rfl
theorem fq6_add_eq (x y : Fq6) : x.add y = ⟨x.c0.add y.c0, x.c1.add y.c1, x.c2.add y.c2⟩ := rfl
theorem fq6_sub_eq (x y : Fq6) : x.sub y = ⟨x.c0.sub y.c0, x.c1.sub y.c1, x.c2.sub y.c2⟩ := rfl
theorem fq6_neg_eq (x : Fq6) : x.neg = ⟨x.c0.neg, x.c1.neg, x.c2.neg⟩ := rfl
theorem fq6_mul_eq (x y : Fq6) : x.mul y =
    ⟨(x.c0.mul y.c0).add ((((x.c1.add x.c2).mul (y.c1.add y.c2)).sub ((x.c1.mul y.c1).add (x.c2.mul y.c2))).mulXi),
     (((x.c0.add x.c1).mul (y.c0.add y.c1)).sub ((x.c0.mul y.c0).add (x.c1.mul y.c1))).add (x.c2.mul y.c2).mulXi,
     (((x.c0.add x.c2).mul (y.c0.add y.c2)).sub ((x.c0.mul y.c0).add (x.c2.mul y.c2))).add (x.c1.mul y.c1)⟩ := rfl
theorem fq6_mulV_eq (x : Fq6) : x.mulV = ⟨x.c2.mulXi, x.c0, x.c1⟩ := rfl
theorem fq6_scale_eq (x : Fq6) (k : Nat) : x.scale k = ⟨x.c0.scale k, x.c1.scale k, x.c2.scale k⟩ := rfl

/-- The three cofactors and the norm of `Fq6.inv`. -/
def fq6InvT0 (x : Fq6) : Fq2 := x.c0.sq.sub (x.c1.mul x.c2).mulXi
def fq6InvT1 (x : Fq6) : Fq2 := x.c2.sq.mulXi.sub (x.c0.mul x.c1)
def fq6InvT2 (x : Fq6) : Fq2 := x.c1.sq.sub (x.c0.mul x.c2)
def fq6InvD (x : Fq6) : Fq2 :=
  (x.c0.mul (fq6InvT0 x)).add (((x.c2.mul (fq6InvT1 x)).add (x.c1.mul (fq6InvT2 x))).mulXi)

theorem fq6_inv_eq (x : Fq6) : x.inv =
    ⟨(fq6InvT0 x).mul (fq6InvD x).inv, (fq6InvT1 x).mul (fq6InvD x).inv,
     (fq6InvT2 x).mul (fq6InvD x).inv⟩ := rfl
theorem fq6_beq_eq (x y : Fq6) : (x == y) = (x.c0 == y.c0 && (x.c1 == y.c1 && x.c2 == y.c2)) := rfl

theorem fq12_one_eq : Fq12.one = ⟨Fq6.one, Fq6.zero⟩ := rfl
theorem fq12_ofFq2_eq (x : Fq2) : Fq12.ofFq2 x = ⟨⟨x, Fq2.zero, Fq2.zero⟩, Fq6.zero⟩ := rfl
theorem fq12_add_eq (x y : Fq12) : x.add y = ⟨x.d0.add y.d0, x.d1.add y.d1⟩ := rfl
theorem fq12_mul_eq (x y : Fq12) : x.mul y =
    ⟨(x.d0.mul y.d0).add (x.d1.mul y.d1).mulV,
     ((x.d0.add x.d1).mul (y.d0.add y.d1)).sub ((x.d0.mul y.d0).add (x.d1.mul y.d1))⟩ := rfl
theorem fq12_sq_eq (x : Fq12) : x.sq = x.mul x := rfl
theorem fq12_scale_eq (x : Fq12) (k : Nat) : x.scale k = ⟨x.d0.scale k, x.d1.scale k⟩ := rfl
theorem fq12_conj_eq (x : Fq12) : x.conj = ⟨x.d0, x.d1.neg⟩ := rfl
theorem fq12_inv_eq (x : Fq12) : x.inv =
    ⟨x.d0.mul ((x.d0.mul x.d0).sub (x.d1.mul x.d1).mulV).inv,
     (x.d1.mul ((x.d0.mul x.d0).sub (x.d1.mul x.d1).mulV).inv).neg⟩ := rfl
theorem fq12_beq_eq (x y : Fq12) : (x == y) = (x.d0 == y.d0 && x.d1 == y.d1) := rfl

/-- A `for` loop whose body yields `f j s` or `g j s` by a test on the index is a fold. -/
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

/-- One round of `Fq12.pow`: square, then multiply by $x$ if bit $n - 1 - i$ of $e$ is set. -/
def fq12PowStep (x : Fq12) (e n : Nat) (acc : Fq12) (i : Nat) : Fq12 :=
  if (e >>> (n - 1 - i)) % 2 == 1 then acc.sq.mul x else acc.sq

theorem fq12_pow_eq (x : Fq12) (e : Nat) :
    x.pow e = (List.range' 0 (e.log2 + 1)).foldl (fq12PowStep x e (e.log2 + 1)) Fq12.one := by
  unfold Fq12.pow
  simp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  rw [forIn_ite_idx]
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rfl

/-- One round of `Fq2.pow`. -/
def fq2PowStep (x : Fq2) (e n : Nat) (acc : Fq2) (i : Nat) : Fq2 :=
  if (e >>> (n - 1 - i)) % 2 == 1 then acc.sq.mul x else acc.sq

theorem fq2_pow_eq (x : Fq2) (e : Nat) :
    x.pow e = (List.range' 0 (e.log2 + 1)).foldl (fq2PowStep x e (e.log2 + 1)) Fq2.one := by
  unfold Fq2.pow
  simp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', forIn_ite_idx]
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rfl

/-! ### The final exponentiation -/

theorem blsX_eq : blsX = 0xd201000000010000 := rfl

/-- $\gamma^k$ by repeated multiplication from 1, as `frobGammas` builds it. -/
def gpow (g : Fq2) : Nat → Fq2
  | 0 => Fq2.one
  | k + 1 => (gpow g k).mul g

theorem frobGamma_eq : frobGamma = Fq2.pow ⟨1, 1⟩ ((Fq.P - 1) / 6) := rfl

theorem frobGammas_eq : frobGammas =
    #[gpow frobGamma 0, gpow frobGamma 1, gpow frobGamma 2, gpow frobGamma 3, gpow frobGamma 4,
      gpow frobGamma 5] := by
  unfold frobGammas
  simp only [Id.run]
  generalize frobGamma = g
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp [List.range', Std.Legacy.Range.size, gpow, Array.back!]
  rfl

theorem frob_eq (f : Fq12) : frob f =
    ⟨⟨f.d0.c0.conj.mul (gpow frobGamma 0), f.d0.c1.conj.mul (gpow frobGamma 2),
      f.d0.c2.conj.mul (gpow frobGamma 4)⟩,
     ⟨f.d1.c0.conj.mul (gpow frobGamma 1), f.d1.c1.conj.mul (gpow frobGamma 3),
      f.d1.c2.conj.mul (gpow frobGamma 5)⟩⟩ := by
  unfold frob
  rw [frobGammas_eq]
  rfl

theorem powX_eq (f : Fq12) : powX f = (f.pow blsX).conj := rfl

/-- The steps of `finalExp`. -/
def feF1 (f : Fq12) : Fq12 := f.conj.mul f.inv
def feF2 (f : Fq12) : Fq12 := (frob (frob (feF1 f))).mul (feF1 f)
def feT0 (f : Fq12) : Fq12 := (powX (feF2 f)).mul (feF2 f).conj
def feT1 (f : Fq12) : Fq12 := (powX (feT0 f)).mul (feT0 f).conj
def feT2 (f : Fq12) : Fq12 := (powX (feT1 f)).mul (frob (feT1 f))
def feT3 (f : Fq12) : Fq12 := ((powX (powX (feT2 f))).mul (frob (frob (feT2 f)))).mul (feT2 f).conj

theorem finalExp_eq (f : Fq12) : finalExp f = (feT3 f).mul ((feF2 f).sq.mul (feF2 f)) := rfl

theorem pairingCheck_eq (pairs : List (G1.Aff × G2)) :
    pairingCheck pairs = (finalExp (pairs.foldl (fun acc pq => acc.mul (miller pq.1 pq.2)) Fq12.one) == Fq12.one) := rfl

/-! ### The Miller loop -/

theorem w_eq : w = ⟨Fq6.zero, Fq6.one⟩ := rfl
theorem wInv_eq : wInv = w.inv := rfl
theorem wInv3_eq : wInv3 = wInv.mul (wInv.mul wInv) := rfl

/-- The coefficients of the line with slope `lam` through $(x_t, y_t)$, untwisted. -/
def lineCoeffs (lam xt yt : Fq2) : Fq12 × Fq12 :=
  ((Fq12.ofFq2 lam.neg).mul wInv, (Fq12.ofFq2 ((lam.mul xt).sub yt)).mul wInv3)

/-- The doubling step of `lines`: slope, then the doubled point. -/
def g2DblLam (tx ty : Fq2) : Fq2 := (tx.sq.scale 3).mul (ty.add ty).inv
def g2DblX (tx ty : Fq2) : Fq2 := (g2DblLam tx ty).sq.sub (tx.add tx)
def g2DblY (tx ty : Fq2) : Fq2 := ((g2DblLam tx ty).mul (tx.sub (g2DblX tx ty))).sub ty
/-- The addition step of `lines` (adding $Q$). -/
def g2AddLam (q : G2) (tx ty : Fq2) : Fq2 := (q.y.sub ty).mul (q.x.sub tx).inv
def g2AddX (q : G2) (tx ty : Fq2) : Fq2 := ((g2AddLam q tx ty).sq.sub tx).sub q.x
def g2AddY (q : G2) (tx ty : Fq2) : Fq2 := ((g2AddLam q tx ty).mul (tx.sub (g2AddX q tx ty))).sub ty

abbrev LinesState := Array (Fq12 × Fq12) × Fq2 × Fq2

def linesDbl (s : LinesState) : LinesState :=
  (s.1.push (lineCoeffs (g2DblLam s.2.1 s.2.2) s.2.1 s.2.2), g2DblX s.2.1 s.2.2, g2DblY s.2.1 s.2.2)
def linesAdd (q : G2) (s : LinesState) : LinesState :=
  (s.1.push (lineCoeffs (g2AddLam q s.2.1 s.2.2) s.2.1 s.2.2), g2AddX q s.2.1 s.2.2, g2AddY q s.2.1 s.2.2)

/-- One step of `lines`: a doubling, then an addition when bit $n - 1 - i$ of $X$ is set. -/
def linesStep (q : G2) (X : Nat) (s : LinesState) (i : Nat) : LinesState :=
  if (X >>> (X.log2 - 1 - i)) % 2 == 1 then linesAdd q (linesDbl s) else linesDbl s

theorem lines_eq (q : G2) :
    lines q = ((List.range' 0 blsX.log2).foldl (linesStep q blsX) (#[], q.x, q.y)).1 := by
  unfold lines
  simp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', forIn_ite_idx]
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  generalize blsX = X
  rfl

/-- The line at $P$: $B + A x_P$, plus $y_P$ in the constant coordinate. -/
def evalLineAt (p : G1.Aff) (l : Fq12 × Fq12) : Fq12 :=
  ⟨⟨(l.2.add (l.1.scale p.x)).d0.c0.add ⟨p.y, 0⟩, (l.2.add (l.1.scale p.x)).d0.c1,
    (l.2.add (l.1.scale p.x)).d0.c2⟩, (l.2.add (l.1.scale p.x)).d1⟩

/-- One step of `miller` on $(f, k)$: square and multiply by line $k$, and by line $k + 1$ when
    bit $n - 1 - i$ of $X$ is set. -/
def millerStep (p : G1.Aff) (ls : Array (Fq12 × Fq12)) (X : Nat) (s : Fq12 × Nat) (i : Nat) : Fq12 × Nat :=
  if (X >>> (X.log2 - 1 - i)) % 2 == 1 then
    ((s.1.sq.mul (evalLineAt p ls[s.2]!)).mul (evalLineAt p ls[s.2 + 1]!), s.2 + 1 + 1)
  else (s.1.sq.mul (evalLineAt p ls[s.2]!), s.2 + 1)

theorem miller_eq (p : G1.Aff) (q : G2) : miller p q =
    if (p.inf || q.inf) = true then Fq12.one
    else ((List.range' 0 blsX.log2).foldl (millerStep p (lines q) blsX) (Fq12.one, 0)).1.conj := by
  unfold miller
  simp only [Id.run]
  split
  · rfl
  · rw [Std.Legacy.Range.forIn_eq_forIn_range', forIn_ite_idx]
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
    generalize lines q = ls
    generalize blsX = X
    rfl

end Tower

/-! ## G1 (`JamCrypto.G1`), without `let`s -/

section G1
open JamCrypto.G1

theorem jac_zero_eq : Jac.zero = ⟨1, 1, 0⟩ := rfl
theorem aff_toJac_eq (p : Aff) : p.toJac = if p.inf = true then Jac.zero else ⟨p.x, p.y, 1⟩ := rfl
theorem onCurve_eq (p : Aff) : onCurve p = (p.inf || Fq.sq p.y == Fq.add (Fq.mul (Fq.sq p.x) p.x) 4) := rfl
theorem negJ_eq (p : Jac) : negJ p = ⟨p.x, Fq.neg p.y, p.z⟩ := rfl

/-- The pieces of `dbl` (dbl-2009-l). -/
def dblC (p : Jac) : Nat := Fq.sq (Fq.sq p.y)
def dblD0 (p : Jac) : Nat := Fq.sub (Fq.sub (Fq.sq (Fq.add p.x (Fq.sq p.y))) (Fq.sq p.x)) (dblC p)
def dblD (p : Jac) : Nat := Fq.add (dblD0 p) (dblD0 p)
def dblE (p : Jac) : Nat := Fq.add (Fq.add (Fq.sq p.x) (Fq.sq p.x)) (Fq.sq p.x)
def dblX (p : Jac) : Nat := Fq.sub (Fq.sq (dblE p)) (Fq.add (dblD p) (dblD p))
def dblC8 (p : Jac) : Nat :=
  Fq.add (Fq.add (Fq.add (dblC p) (dblC p)) (Fq.add (dblC p) (dblC p))) (Fq.add (Fq.add (dblC p) (dblC p)) (Fq.add (dblC p) (dblC p)))
def dblY (p : Jac) : Nat := Fq.sub (Fq.mul (dblE p) (Fq.sub (dblD p) (dblX p))) (dblC8 p)
def dblZ (p : Jac) : Nat := Fq.mul (Fq.add p.y p.y) p.z

theorem dbl_eq (p : Jac) : dbl p =
    if (p.z == 0 || p.y == 0) = true then Jac.zero else ⟨dblX p, dblY p, dblZ p⟩ := rfl

/-- The pieces of `addMixed` (madd-2007-bl). -/
def maddZ1 (p : Jac) : Nat := Fq.sq p.z
def maddH (p : Jac) (q : Aff) : Nat := Fq.sub (Fq.mul q.x (maddZ1 p)) p.x
def maddR0 (p : Jac) (q : Aff) : Nat := Fq.sub (Fq.mul (Fq.mul q.y p.z) (maddZ1 p)) p.y
def maddR (p : Jac) (q : Aff) : Nat := Fq.add (maddR0 p q) (maddR0 p q)
def maddHH (p : Jac) (q : Aff) : Nat := Fq.sq (maddH p q)
def maddI (p : Jac) (q : Aff) : Nat := Fq.add (Fq.add (maddHH p q) (maddHH p q)) (Fq.add (maddHH p q) (maddHH p q))
def maddJ (p : Jac) (q : Aff) : Nat := Fq.mul (maddH p q) (maddI p q)
def maddV (p : Jac) (q : Aff) : Nat := Fq.mul p.x (maddI p q)
def maddX (p : Jac) (q : Aff) : Nat := Fq.sub (Fq.sub (Fq.sq (maddR p q)) (maddJ p q)) (Fq.add (maddV p q) (maddV p q))
def maddYJ (p : Jac) (q : Aff) : Nat := Fq.mul p.y (maddJ p q)
def maddY (p : Jac) (q : Aff) : Nat :=
  Fq.sub (Fq.mul (maddR p q) (Fq.sub (maddV p q) (maddX p q))) (Fq.add (maddYJ p q) (maddYJ p q))
def maddZ (p : Jac) (q : Aff) : Nat := Fq.sub (Fq.sub (Fq.sq (Fq.add p.z (maddH p q))) (maddZ1 p)) (maddHH p q)

theorem addMixed_eq (p : Jac) (q : Aff) : addMixed p q =
    if q.inf = true then p else if (p.z == 0) = true then q.toJac else
    if (maddH p q == 0) = true then (if (maddR p q == 0) = true then dbl p else Jac.zero) else
    ⟨maddX p q, maddY p q, maddZ p q⟩ := rfl

/-- The pieces of `addJ` (add-2007-bl). -/
def addZ1 (p : Jac) : Nat := Fq.sq p.z
def addZ2 (q : Jac) : Nat := Fq.sq q.z
def addU1 (p q : Jac) : Nat := Fq.mul p.x (addZ2 q)
def addS1 (p q : Jac) : Nat := Fq.mul (Fq.mul p.y q.z) (addZ2 q)
def addH (p q : Jac) : Nat := Fq.sub (Fq.mul q.x (addZ1 p)) (addU1 p q)
def addR0 (p q : Jac) : Nat := Fq.sub (Fq.mul (Fq.mul q.y p.z) (addZ1 p)) (addS1 p q)
def addR (p q : Jac) : Nat := Fq.add (addR0 p q) (addR0 p q)
def addI (p q : Jac) : Nat := Fq.sq (Fq.add (addH p q) (addH p q))
def addJJ (p q : Jac) : Nat := Fq.mul (addH p q) (addI p q)
def addV (p q : Jac) : Nat := Fq.mul (addU1 p q) (addI p q)
def addX (p q : Jac) : Nat := Fq.sub (Fq.sub (Fq.sq (addR p q)) (addJJ p q)) (Fq.add (addV p q) (addV p q))
def addSJ (p q : Jac) : Nat := Fq.mul (addS1 p q) (addJJ p q)
def addY (p q : Jac) : Nat :=
  Fq.sub (Fq.mul (addR p q) (Fq.sub (addV p q) (addX p q))) (Fq.add (addSJ p q) (addSJ p q))
def addZ (p q : Jac) : Nat := Fq.mul (Fq.sub (Fq.sub (Fq.sq (Fq.add p.z q.z)) (addZ1 p)) (addZ2 q)) (addH p q)

theorem addJ_eq (p q : Jac) : addJ p q =
    if (p.z == 0) = true then q else if (q.z == 0) = true then p else
    if (addH p q == 0) = true then (if (addR p q == 0) = true then dbl p else Jac.zero) else
    ⟨addX p q, addY p q, addZ p q⟩ := rfl

theorem toAff_eq (p : Jac) : p.toAff =
    if (p.z == 0) = true then ⟨0, 0, true⟩ else
    ⟨Fq.mul p.x (Fq.sq (Fq.inv p.z)), Fq.mul p.y (Fq.mul (Fq.sq (Fq.inv p.z)) (Fq.inv p.z)), false⟩ := rfl

/-- One round of `G1.smul`: double, then add $p$ if bit $n - 1 - i$ of $k$ is set. -/
def smulStep (p : Jac) (k n : Nat) (acc : Jac) (i : Nat) : Jac :=
  if (k >>> (n - 1 - i)) % 2 == 1 then addJ (dbl acc) p else dbl acc

theorem smul_eq (p : Jac) (k : Nat) :
    smul p k = (List.range' 0 (k.log2 + 1)).foldl (smulStep p k (k.log2 + 1)) Jac.zero := by
  unfold smul
  simp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', forIn_ite_idx]
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rfl

/-- A `for` loop whose body yields `f j s` is a fold. -/
theorem forIn_yield_foldl {σ : Type} (l : List Nat) (f : Nat → σ → σ) (init : σ) :
    forIn (m := Id) l init (fun j s => pure (ForInStep.yield (f j s))) = pure (l.foldl (fun s j => f j s) init) := by
  induction l generalizing init with
  | nil => rfl
  | cons x l ih => rw [List.forIn_cons]; exact ih (f x init)

/-- A `for` loop whose body yields `f j s` or `g j s` by a test on the index and state is a fold. -/
theorem forIn_ite_state {σ : Type} (l : List Nat) (c : Nat → σ → Bool) (f g : Nat → σ → σ) (init : σ) :
    (forIn (m := Id) l init (fun j s => if c j s = true then pure (ForInStep.yield (f j s))
      else pure (ForInStep.yield (g j s)))) =
      pure (l.foldl (fun s j => if c j s = true then f j s else g j s) init) := by
  induction l generalizing init with
  | nil => rfl
  | cons x l ih =>
    rw [List.forIn_cons]
    by_cases h : c x init = true
    · simp only [h, ↓reduceIte]
      show (forIn (m := Id) l (f x init) _) = _
      rw [ih]; simp [h]
    · simp only [h, ↓reduceIte, Bool.false_eq_true]
      show (forIn (m := Id) l (g x init) _) = _
      rw [ih]; simp [h]

/-- `pure` in `Id` (to rewrite with, instead of a definitional check that may evaluate). -/
theorem id_pure_eq {α : Type} (a : α) : (pure a : Id α) = a := rfl

/-- As `forIn_ite_state`, with a decidable proposition as the test. -/
theorem forIn_ite_prop {σ : Type} (l : List Nat) (c : Nat → σ → Prop) [∀ j s, Decidable (c j s)]
    (f g : Nat → σ → σ) (init : σ) :
    (forIn (m := Id) l init (fun j s => if c j s then pure (ForInStep.yield (f j s))
      else pure (ForInStep.yield (g j s)))) =
      pure (l.foldl (fun s j => if c j s then f j s else g j s) init) := by
  induction l generalizing init with
  | nil => rfl
  | cons x l ih =>
    rw [List.forIn_cons]
    by_cases h : c x init
    · simp only [h, ↓reduceIte]
      show (forIn (m := Id) l (f x init) _) = _
      rw [ih]; simp [h]
    · simp only [h, ↓reduceIte]
      show (forIn (m := Id) l (g x init) _) = _
      rw [ih]; simp [h]

/-- The cost of window width $c$ for $n$ points. -/
def winCost (n c : Nat) : Nat := (scalarBits + c - 1) / c * (n + 2 ^ (c + 1))

def winStep (n : Nat) (s : Nat × Nat) (c : Nat) : Nat × Nat :=
  if winCost n c < s.2 then (c, winCost n c) else (s.1, s.2)

theorem window_eq (n : Nat) :
    window n = ((List.range' 2 15).foldl (winStep n) (1, (scalarBits + 0) * (n + 4))).1 := by
  unfold window
  simp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', forIn_ite_prop]
  have hf : (fun (s : Nat × Nat) (c : Nat) => if (scalarBits + c - 1) / c * (n + 2 ^ (c + 1)) < s.2
      then (c, (scalarBits + c - 1) / c * (n + 2 ^ (c + 1))) else (s.1, s.2)) = winStep n := by
    funext s c; rfl
  simp only [Std.Legacy.Range.size, Nat.div_one]
  rw [hf, show 17 - 2 + 1 - 1 = 15 from rfl, pure_bind, id_pure_eq]

/-- The $c$-bit digit of $k$ at bit $lo$. -/
def msmDigit (k lo c : Nat) : Nat := k >>> lo &&& 2 ^ c - 1

/-- The buckets of window $w$: each point added (mixed) into the bucket of its digit. -/
def msmBuckets (pts : Array Aff) (ks : Array Nat) (n c w : Nat) : Array Jac :=
  (List.range' 0 n).foldl (fun B i => if (msmDigit ks[i]! (w * c) c != 0) = true
      then B.modify (msmDigit ks[i]! (w * c) c) (fun x => addMixed x pts[i]!) else B)
    (Array.replicate (2 ^ c) Jac.zero)

/-- $\sum_d d \cdot B_d$ by running sums from the top bucket. -/
def msmSum (c : Nat) (B : Array Jac) : Jac :=
  ((List.range' 0 (2 ^ c - 1)).foldl (fun s k =>
      (addJ s.1 B[2 ^ c - 1 - k]!, addJ s.2 (addJ s.1 B[2 ^ c - 1 - k]!))) (Jac.zero, Jac.zero)).2

/-- One window of `msm`: $c$ doublings of the accumulator, then the window's sum added. -/
def msmWin (pts : Array Aff) (ks : Array Nat) (n c nw : Nat) (acc : Jac) (wi : Nat) : Jac :=
  addJ ((List.range' 0 c).foldl (fun a _ => dbl a) acc) (msmSum c (msmBuckets pts ks n c (nw - 1 - wi)))

theorem msm_eq (pts : Array Aff) (ks : Array Nat) : msm pts ks =
    (List.range' 0 ((scalarBits + window (min pts.size ks.size) - 1) / window (min pts.size ks.size))).foldl
      (msmWin pts ks (min pts.size ks.size) (window (min pts.size ks.size))
        ((scalarBits + window (min pts.size ks.size) - 1) / window (min pts.size ks.size))) Jac.zero := by
  unfold msm
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, forIn_yield_foldl, forIn_ite_state, pure_bind, bind_pure_comp,
    map_pure]
  generalize min pts.size ks.size = n
  generalize window n = c
  rw [id_pure_eq]
  congr 1

theorem inSubgroup_eq (p : Aff) : inSubgroup p = (p.inf || (smul p.toJac Fr.R).z == 0) := rfl

end G1

end Spec.Bls12381
