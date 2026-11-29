import JamCrypto.Bls12381Field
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

end Spec.Bls12381
