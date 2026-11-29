import JamCrypto.Modular
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! # Characterisation of jam-lean's modular arithmetic (`JamCrypto.Modular`)

The refinement proofs of `crates/jam-crypto-field` and `crates/jam-bandersnatch` use jam-lean's
modular arithmetic only through these lemmas: `powMod_eq` ($a^e \bmod m$), `invMod_eq`,
`subMod_eq`, `isSquare_eq`. -/

namespace Spec.CryptoField

open JamCrypto.Modular

/-- A `for` loop over a list whose body yields `f s` or `g s` by a test on the state iterates. -/
theorem forIn_ite_iterate {α σ : Type} (l : List α) (c : σ → Bool) (f g : σ → σ) (init : σ) :
    (forIn (m := Id) l init (fun _ s => if c s = true then pure (ForInStep.yield (f s))
      else pure (ForInStep.yield (g s)))) =
      pure ((fun s => if c s = true then f s else g s)^[l.length] init) := by
  induction l generalizing init with
  | nil => rfl
  | cons x l ih =>
    rw [List.forIn_cons]
    by_cases h : c init = true
    · simp only [h, ↓reduceIte]
      show (forIn (m := Id) l (f init) _) = _
      rw [ih]; simp [Function.iterate_succ_apply, h]
    · simp only [h, ↓reduceIte, Bool.false_eq_true]
      show (forIn (m := Id) l (g init) _) = _
      rw [ih]; simp [Function.iterate_succ_apply, h]

/-- One step of `powMod`'s loop. -/
def powStep (m : Nat) (s : Nat × Nat × Nat) : Nat × Nat × Nat :=
  if s.2.2 % 2 == 1 then (s.1 * s.2.1 % m, s.2.1 * s.2.1 % m, s.2.2 / 2)
  else (s.1, s.2.1 * s.2.1 % m, s.2.2 / 2)

theorem powStep_inv (a e m j : Nat) :
    let s := (powStep m)^[j] (1 % m, a % m, e)
    s.1 % m = s.1 ∧ (s.1 * s.2.1 ^ s.2.2) % m = a ^ e % m ∧ s.2.2 = e / 2 ^ j := by
  induction j with
  | zero =>
    simp only [Function.iterate_zero, id, pow_zero, Nat.div_one, and_true]
    refine ⟨Nat.mod_mod _ _, ?_⟩
    apply (ZMod.natCast_eq_natCast_iff' _ _ m).mp
    push_cast [ZMod.natCast_mod]; ring
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    generalize (powStep m)^[j] (1 % m, a % m, e) = s at *
    obtain ⟨r, b, k⟩ := s
    obtain ⟨h1, h2, h3⟩ := ih
    simp only at h1 h2 h3
    unfold powStep
    simp only
    have hk : e / 2 ^ (j + 1) = k / 2 := by rw [h3, Nat.pow_succ, Nat.div_div_eq_div_mul]
    split
    · rename_i hodd
      have hodd' : k % 2 = 1 := by simpa using hodd
      refine ⟨Nat.mod_mod _ _, ?_, hk.symm⟩
      rw [← h2]
      apply (ZMod.natCast_eq_natCast_iff' _ _ m).mp
      push_cast [ZMod.natCast_mod]
      conv_rhs => rw [← Nat.div_add_mod k 2, hodd']
      ring
    · rename_i heven
      have heven' : k % 2 = 0 := by simp at heven; omega
      refine ⟨h1, ?_, hk.symm⟩
      rw [← h2]
      apply (ZMod.natCast_eq_natCast_iff' _ _ m).mp
      push_cast [ZMod.natCast_mod]
      conv_rhs => rw [← Nat.div_add_mod k 2, heven']
      ring

/-- jam-lean's `powMod` is $a^e \bmod m$. -/
theorem powMod_eq (a e m : Nat) : powMod a e m = a ^ e % m := by
  unfold powMod
  simp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  rw [forIn_ite_iterate]
  simp only [List.length_range', Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  have hfun : (fun (s : Nat × Nat × Nat) => if (s.2.2 % 2 == 1) = true then
      (s.1 * s.2.1 % m, s.2.1 * s.2.1 % m, s.2.2 / 2) else (s.1, s.2.1 * s.2.1 % m, s.2.2 / 2)) =
      powStep m := by funext s; rfl
  rw [hfun]
  obtain ⟨h1, h2, h3⟩ := powStep_inv a e m (e.log2 + 1)
  generalize (powStep m)^[e.log2 + 1] (1 % m, a % m, e) = s at *
  have h0 : s.2.2 = 0 := by
    rw [h3]; apply Nat.div_eq_of_lt; exact Nat.lt_log2_self
  show s.1 = _
  rw [h0, pow_zero, Nat.mul_one, h1] at h2
  exact h2

/-- jam-lean's `invMod` is $a^{p-2} \bmod p$. -/
theorem invMod_eq (a p : Nat) : invMod a p = a ^ (p - 2) % p := by
  unfold invMod; exact powMod_eq _ _ _

theorem subMod_eq (a b p : Nat) : subMod a b p = (a + p - b % p) % p := rfl

theorem isSquare_eq (a p : Nat) : isSquare a p = (a ^ ((p - 1) / 2) % p == 1) := by
  unfold isSquare; rw [powMod_eq]

end Spec.CryptoField
