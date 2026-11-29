import Refines.JamCryptoField.Limbs
import Mathlib.Data.ZMod.Basic

/-! # Montgomery field arithmetic of `crates/jam-crypto-field` (`mont.rs`)

An element is held in Montgomery form: limbs `a` *represent* $x \in [0, p)$ when
$\text{limbsVal}(a) = x \cdot 2^{64N} \bmod p$ (`Repr`). This relation is stated explicitly in every
theorem; the only bridge is `Bridge.limbsVal`, a positional sum.

`ModOk m p` collects the facts about a `Modulus` constant that the proofs need (its limbs are `p`,
$2p < 2^{64N}$, the Montgomery constants are right); it is proved for 𝔽_r and 𝔽_q by computation. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamCryptoField

open jam_crypto_field Bridge

/-- The facts about a `Modulus` constant the proofs use. -/
structure ModOk {N : Usize} (m : mont.Modulus N) (p : Nat) : Prop where
  hN : 0 < N.val
  hp : limbsVal m.p.val = p
  hp2 : 2 * p < 2 ^ (64 * N.val)
  hodd : p % 2 = 1
  hninv : (m.p.val[0]!.val * m.ninv.val + 1) % 2 ^ 64 = 0
  hr1 : limbsVal m.r1.val = 2 ^ (64 * N.val) % p
  hr2 : limbsVal m.r2.val = 2 ^ (64 * N.val) * 2 ^ (64 * N.val) % p

/-- Limbs `a` represent $x \in [0, p)$ in Montgomery form: $\text{limbsVal}(a) = x \cdot 2^{64N} \bmod p$. -/
def Repr {N : Usize} (p : Nat) (a : Std.Array U64 N) (x : Nat) : Prop :=
  limbsVal a.val = x * 2 ^ (64 * N.val) % p ∧ x < p

/-- Equality modulo `p` through `ZMod p`. -/
theorem mod_eq_of_zmod {a b p : Nat} (h : (a : ZMod p) = (b : ZMod p)) : a % p = b % p :=
  (ZMod.natCast_eq_natCast_iff' a b p).mp h

theorem ModOk.pos {N : Usize} {m : mont.Modulus N} {p : Nat} (h : ModOk m p) : 0 < p := by
  have := h.hodd; omega

theorem ModOk.coprime {N : Usize} {m : mont.Modulus N} {p : Nat} (h : ModOk m p) :
    Nat.Coprime (2 ^ (64 * N.val)) p := by
  apply Nat.Coprime.pow_left
  rw [Nat.coprime_two_left]
  exact Nat.odd_iff.mpr h.hodd

theorem Repr.lt {N : Usize} {p : Nat} {a : Std.Array U64 N} {x : Nat} (h : Repr p a x) (hp : 0 < p) :
    limbsVal a.val < p := by
  rw [h.1]; exact Nat.mod_lt _ hp

/-- Cancelling the Montgomery factor: if $c < p$ and $c R \equiv y R^2$, then $c = y R \bmod p$. -/
theorem cancel_R {N : Usize} {m : mont.Modulus N} {p : Nat} (h : ModOk m p) {c y : Nat}
    (hc : c < p) (hcR : c * 2 ^ (64 * N.val) % p = y * 2 ^ (64 * N.val) * 2 ^ (64 * N.val) % p) :
    c = y * 2 ^ (64 * N.val) % p := by
  have hm : c ≡ y * 2 ^ (64 * N.val) [MOD p] :=
    Nat.ModEq.cancel_right_of_coprime (by rw [Nat.gcd_comm]; exact h.coprime) hcR
  rw [← Nat.mod_eq_of_lt hc]; exact hm

@[step] theorem mul_spec {N : Usize} {m : mont.Modulus N} {p : Nat} (h : ModOk m p)
    {a b : Std.Array U64 N} {x y : Nat} (ha : Repr p a x) (hb : Repr p b y) :
    mont.mul m a b ⦃ c => Repr p c (x * y % p) ⦄ := by
  unfold mont.mul
  have hpos := h.pos
  step with mont_mul_spec a b m.p m.ninv h.hN h.hninv (by rw [h.hp]; exact h.hp2)
    (by rw [h.hp]; exact hb.lt hpos) as ⟨c, hc1, hc2⟩
  rw [h.hp] at hc1 hc2
  refine ⟨?_, Nat.mod_lt _ hpos⟩
  apply cancel_R h hc1
  rw [hc2, ha.1, hb.1]
  apply mod_eq_of_zmod
  push_cast [ZMod.natCast_mod]
  ring

@[step] theorem sq_spec {N : Usize} {m : mont.Modulus N} {p : Nat} (h : ModOk m p)
    {a : Std.Array U64 N} {x : Nat} (ha : Repr p a x) :
    mont.sq m a ⦃ c => Repr p c (x * x % p) ⦄ := by
  unfold mont.sq
  have := mul_spec h ha ha
  unfold mont.mul at this
  exact this

@[step] theorem add_spec {N : Usize} {m : mont.Modulus N} {p : Nat} (h : ModOk m p)
    {a b : Std.Array U64 N} {x y : Nat} (ha : Repr p a x) (hb : Repr p b y) :
    mont.add m a b ⦃ c => Repr p c ((x + y) % p) ⦄ := by
  unfold mont.add
  have hpos := h.pos
  step with add_mod_spec a b m.p (by rw [h.hp]; exact h.hp2) (by rw [h.hp]; exact ha.lt hpos)
    (by rw [h.hp]; exact hb.lt hpos) as ⟨c, hc⟩
  refine ⟨?_, Nat.mod_lt _ hpos⟩
  rw [hc, h.hp, ha.1, hb.1, ← Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mul]

@[step] theorem sub_spec {N : Usize} {m : mont.Modulus N} {p : Nat} (h : ModOk m p)
    {a b : Std.Array U64 N} {x y : Nat} (ha : Repr p a x) (hb : Repr p b y) :
    mont.sub m a b ⦃ c => Repr p c ((x + p - y) % p) ⦄ := by
  unfold mont.sub
  have hpos := h.pos
  step with sub_mod_spec a b m.p (by rw [h.hp]; exact ha.lt hpos) (by rw [h.hp]; exact hb.lt hpos)
    as ⟨c, hc⟩
  refine ⟨?_, Nat.mod_lt _ hpos⟩
  rw [hc, h.hp, ha.1, hb.1]
  have hy := hb.2
  have hB : y * 2 ^ (64 * N.val) % p ≤ x * 2 ^ (64 * N.val) % p + p :=
    by have := Nat.mod_lt (y * 2 ^ (64 * N.val)) hpos; omega
  apply mod_eq_of_zmod
  rw [Nat.cast_sub hB, Nat.cast_mul, ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_sub (by omega)]
  push_cast [ZMod.natCast_mod, ZMod.natCast_self]
  ring

theorem limbsVal_replicate_zero (n : Nat) : limbsVal (List.replicate n 0#u64) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

theorem limbsVal_repeat_zero (N : Usize) : limbsVal (Std.Array.repeat N 0#u64).val = 0 := by
  simp only [Std.Array.repeat_val]; exact limbsVal_replicate_zero _

theorem repr_zero {N : Usize} {p : Nat} (hp : 0 < p) : Repr p (Std.Array.repeat N 0#u64) 0 :=
  ⟨by rw [limbsVal_repeat_zero]; simp, hp⟩

@[step] theorem neg_spec {N : Usize} {m : mont.Modulus N} {p : Nat} (h : ModOk m p)
    {a : Std.Array U64 N} {x : Nat} (ha : Repr p a x) :
    mont.neg m a ⦃ c => Repr p c ((0 + p - x) % p) ⦄ := by
  have := sub_spec h (repr_zero (N := N) h.pos) ha
  unfold mont.sub at this
  unfold mont.neg
  exact this

/-- `from_int`: the plain integer $v < p$ (limbs) to the element of value $v$. -/
@[step] theorem from_int_spec {N : Usize} {m : mont.Modulus N} {p : Nat} (h : ModOk m p)
    (a : Std.Array U64 N) (ha : limbsVal a.val < p) :
    mont.from_int m a ⦃ c => Repr p c (limbsVal a.val) ⦄ := by
  unfold mont.from_int
  have hpos := h.pos
  step with mont_mul_spec a m.r2 m.p m.ninv h.hN h.hninv (by rw [h.hp]; exact h.hp2)
    (by rw [h.hp, h.hr2]; exact Nat.mod_lt _ hpos) as ⟨c, hc1, hc2⟩
  rw [h.hp] at hc1 hc2
  refine ⟨?_, ha⟩
  apply cancel_R h hc1
  rw [hc2, h.hr2]
  apply mod_eq_of_zmod
  push_cast [ZMod.natCast_mod]
  ring

/-- `to_int`: the plain integer (limbs) of an element. -/
@[step] theorem to_int_spec {N : Usize} {m : mont.Modulus N} {p : Nat} (h : ModOk m p)
    {a : Std.Array U64 N} {x : Nat} (ha : Repr p a x) (hp1 : 1 < p) :
    mont.to_int m a ⦃ c => limbsVal c.val = x ⦄ := by
  unfold mont.to_int
  have hpos := h.pos
  have hN := h.hN
  step as ⟨one, hone⟩
  have h1 : limbsVal one.val = 1 := by
    rw [hone, Std.Array.set_val_eq, Std.Array.repeat_val]
    obtain ⟨n, hn⟩ : ∃ n, N.val = n + 1 := ⟨N.val - 1, by omega⟩
    rw [hn, List.replicate_succ]
    simp [limbsVal_replicate_zero]
  step with mont_mul_spec a one m.p m.ninv h.hN h.hninv (by rw [h.hp]; exact h.hp2)
    (by rw [h.hp, h1]; exact hp1) as ⟨c, hc1, hc2⟩
  rw [h.hp, h1, Nat.mul_one, ha.1, Nat.mod_mod] at hc2
  rw [h.hp] at hc1
  have hm : limbsVal c.val ≡ x [MOD p] :=
    Nat.ModEq.cancel_right_of_coprime (by rw [Nat.gcd_comm]; exact h.coprime) hc2
  rw [← Nat.mod_eq_of_lt hc1, ← Nat.mod_eq_of_lt ha.2]; exact hm

theorem eq_n_loop_spec {N : Usize} (a b : Std.Array U64 N) (i : Usize) (hi : i.val ≤ N.val) :
    limbs.eq_n_loop a b i ⦃ r => r = decide (a.val.drop i.val = b.val.drop i.val) ⦄ := by
  unfold limbs.eq_n_loop
  split
  · have hiN : i.val < N.val := by scalar_tac
    have hda := List.drop_eq_getElem_cons (l := a.val) (i := i.val) (by simp; exact hiN)
    have hdb := List.drop_eq_getElem_cons (l := b.val) (i := i.val) (by simp; exact hiN)
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    split
    · rename_i hne
      simp only [WP.spec_ok]
      rw [hda, hdb]
      simp only [List.cons.injEq, ← hx, ← hy]
      have : x ≠ y := by simpa using hne
      simp [this]
    · rename_i heq
      have : x = y := UScalar.eq_of_val_eq (by simpa using heq)
      step as ⟨i3, hi3⟩
      step with eq_n_loop_spec a b i3 (by scalar_tac) as ⟨r, hr⟩
      rw [hr, hda, hdb, hi3]
      simp [← hx, ← hy, this]
  · have hN : i.val = N.val := by scalar_tac
    simp [hN]
termination_by N.val - i.val
decreasing_by scalar_decr_tac

@[step] theorem eq_n_spec {N : Usize} (a b : Std.Array U64 N) :
    limbs.eq_n a b ⦃ r => r = decide (a = b) ⦄ := by
  unfold limbs.eq_n
  step with eq_n_loop_spec a b 0#usize (by simp) as ⟨r, hr⟩
  rw [hr]
  simp only [List.drop_zero, decide_eq_decide]
  exact ⟨fun h => Std.Array.ext _ _ h, fun h => h ▸ rfl⟩

theorem repr_eq_iff {N : Usize} {m : mont.Modulus N} {p : Nat} (h : ModOk m p)
    {a b : Std.Array U64 N} {x y : Nat} (ha : Repr p a x) (hb : Repr p b y) : a = b ↔ x = y := by
  constructor
  · intro hab
    have h1 : x * 2 ^ (64 * N.val) % p = y * 2 ^ (64 * N.val) % p := by rw [← ha.1, ← hb.1, hab]
    have hm : x ≡ y [MOD p] :=
      Nat.ModEq.cancel_right_of_coprime (by rw [Nat.gcd_comm]; exact h.coprime) h1
    rw [← Nat.mod_eq_of_lt ha.2, ← Nat.mod_eq_of_lt hb.2]; exact hm
  · intro hxy
    apply arrVal_injective
    unfold arrVal
    rw [ha.1, hb.1, hxy]

@[step] theorem eq_spec {N : Usize} {m : mont.Modulus N} {p : Nat} (h : ModOk m p)
    {a b : Std.Array U64 N} {x y : Nat} (ha : Repr p a x) (hb : Repr p b y) :
    mont.eq a b ⦃ r => r = decide (x = y) ⦄ := by
  unfold mont.eq
  step as ⟨r, hr⟩
  rw [hr]; simp only [decide_eq_decide]; exact repr_eq_iff h ha hb

@[step] theorem is_zero_spec {N : Usize} {m : mont.Modulus N} {p : Nat} (h : ModOk m p)
    {a : Std.Array U64 N} {x : Nat} (ha : Repr p a x) :
    mont.is_zero a ⦃ r => r = decide (x = 0) ⦄ := by
  unfold mont.is_zero
  step as ⟨r, hr⟩
  rw [hr]; simp only [decide_eq_decide]; exact repr_eq_iff h ha (repr_zero h.pos)

end Refines.JamCryptoField
