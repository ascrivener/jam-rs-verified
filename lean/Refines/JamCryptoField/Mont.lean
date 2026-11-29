import Refines.JamCryptoField.Limbs
import Mathlib.Data.ZMod.Basic
import Spec.CryptoField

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

/-! ## Exponentiation -/

theorem pow_inner_spec {N : Usize} {m : mont.Modulus N} {p : Nat} (h : ModOk m p)
    (r b : Std.Array U64 N) (w : U64) (k : I32) (u v : Nat) (hr : Repr p r u) (hb : Repr p b v)
    (hk0 : 0 ≤ k.val) (hk : k.val ≤ 64) :
    mont.pow_loop0_loop0 m.p m.ninv r b w k ⦃ res =>
      Repr p res.1 (u * v ^ (w.val % 2 ^ (64 - k.val.toNat)) % p) ∧
      Repr p res.2 (v ^ (2 ^ (64 - k.val.toNat)) % p) ⦄ := by
  unfold mont.pow_loop0_loop0
  have hpos := h.pos
  split
  · have hk' : k.val < 64 := by scalar_tac
    step as ⟨i1, hi1⟩
    have hb2 := mul_spec (m := m) h hb hb
    unfold mont.mul at hb2
    by_cases hodd : i1 = 1#u64
    · simp only [hodd, ↓reduceIte]
      have hr2 := mul_spec (m := m) h hr hb
      unfold mont.mul at hr2
      step with hr2 as ⟨r1, hr1⟩
      step with hb2 as ⟨b1, hb1⟩
      step as ⟨w1, hw1⟩
      step as ⟨k1, hk1⟩
      step with pow_inner_spec h r1 b1 w1 k1 _ _ hr1 hb1 (by scalar_tac) (by scalar_tac) as ⟨res, hres1, hres2⟩
      have hn : 64 - k.val.toNat = (64 - k1.val.toNat) + 1 := by scalar_tac
      have hw : w.val % 2 = 1 := by have := congrArg UScalar.val hodd; simp [hi1] at this; omega
      refine ⟨?_, ?_⟩
      · convert hres1 using 1
        apply Eq.symm; apply mod_eq_of_zmod
        rw [hn, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mod_mul, hw, hw1]
        push_cast [ZMod.natCast_mod]; ring
      · convert hres2 using 1
        apply Eq.symm; apply mod_eq_of_zmod
        rw [hn]; push_cast [ZMod.natCast_mod]; ring
    · simp only [hodd, ↓reduceIte]
      step with hb2 as ⟨b1, hb1⟩
      step as ⟨w1, hw1⟩
      step as ⟨k1, hk1⟩
      step with pow_inner_spec h r b1 w1 k1 _ _ hr hb1 (by scalar_tac) (by scalar_tac) as ⟨res, hres1, hres2⟩
      have hn : 64 - k.val.toNat = (64 - k1.val.toNat) + 1 := by scalar_tac
      have hw : w.val % 2 = 0 := by
        have : i1.val ≠ 1 := fun h' => hodd (UScalar.eq_of_val_eq (by simpa using h'))
        rw [hi1] at this; omega
      refine ⟨?_, ?_⟩
      · convert hres1 using 1
        apply Eq.symm; apply mod_eq_of_zmod
        rw [hn, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mod_mul, hw, hw1]
        push_cast [ZMod.natCast_mod]; ring
      · convert hres2 using 1
        apply Eq.symm; apply mod_eq_of_zmod
        rw [hn]; push_cast [ZMod.natCast_mod]; ring
  · have hk64 : k.val = 64 := by scalar_tac
    simp only [WP.spec_ok]
    have : (64 - k.val.toNat) = 0 := by rw [hk64]; rfl
    rw [this, pow_zero, Nat.mod_one, pow_zero, Nat.mul_one, pow_one]
    exact ⟨⟨by rw [hr.1, Nat.mod_eq_of_lt hr.2], Nat.mod_lt _ hpos⟩,
      ⟨by rw [hb.1, Nat.mod_eq_of_lt hb.2], Nat.mod_lt _ hpos⟩⟩
termination_by 64 - k.val.toNat
decreasing_by all_goals (simp at *; omega)

theorem pow_outer_spec {N : Usize} {m : mont.Modulus N} {p : Nat} (h : ModOk m p)
    (e r b : Std.Array U64 N) (i : Usize) (u v : Nat) (hr : Repr p r u) (hb : Repr p b v)
    (hi : i.val ≤ N.val) :
    mont.pow_loop0 m.p m.ninv e r b i ⦃ res =>
      Repr p res (u * v ^ (limbsVal (e.val.drop i.val)) % p) ⦄ := by
  unfold mont.pow_loop0
  split
  · have hiN : i.val < N.val := by scalar_tac
    step as ⟨w, hw⟩
    step with pow_inner_spec h r b w 0#i32 u v hr hb (by simp) (by simp) as ⟨r1, b1, hr1, hb1⟩
    step as ⟨i2, hi2⟩
    step with pow_outer_spec h e r1 b1 i2 _ _ hr1 hb1 (by scalar_tac) as ⟨res, hres⟩
    convert hres using 1
    apply mod_eq_of_zmod
    have hw64 : w.val % 2 ^ 64 = w.val := Nat.mod_eq_of_lt (by scalar_tac)
    simp only [Nat.sub_zero, hw64] at hr1 hb1
    rw [hi2, limbsVal_drop e.val i.val (by simp; exact hiN), ← hw, pow_add, pow_mul]
    simp only [Nat.sub_zero, hw64]
    generalize v ^ 2 ^ 64 = V
    generalize limbsVal (e.val.drop (i.val + 1)) = S
    push_cast [ZMod.natCast_mod]; ring
  · have hN : i.val = N.val := by scalar_tac
    simp only [WP.spec_ok, hN, List.drop_of_length_le (show e.val.length ≤ N.val by simp),
      limbsVal_nil, pow_zero, Nat.mul_one]
    exact ⟨by rw [hr.1, Nat.mod_eq_of_lt hr.2], Nat.mod_lt _ h.pos⟩
termination_by N.val - i.val
decreasing_by scalar_decr_tac

theorem repr_one {N : Usize} {m : mont.Modulus N} {p : Nat} (h : ModOk m p) (hp1 : 1 < p) :
    Repr p m.r1 1 := ⟨by rw [h.hr1, Nat.one_mul], hp1⟩

/-- $x^e \bmod p$ for the integer $e$ = `limbsVal e`. -/
@[step] theorem pow_spec {N : Usize} {m : mont.Modulus N} {p : Nat} (h : ModOk m p) (hp1 : 1 < p)
    {a : Std.Array U64 N} {x : Nat} (ha : Repr p a x) (e : Std.Array U64 N) :
    mont.pow m a e ⦃ r => Repr p r (x ^ limbsVal e.val % p) ⦄ := by
  unfold mont.pow
  step with pow_outer_spec h e m.r1 a 0#usize 1 x (repr_one h hp1) ha (by simp) as ⟨r, hr⟩
  simpa using hr

/-! ## Square roots (Tonelli–Shanks, step for step as jam-lean's `sqrtTS`) -/

theorem mont_mul_repr {N : Usize} {m : mont.Modulus N} {p : Nat} (h : ModOk m p)
    {a b : Std.Array U64 N} {x y : Nat} (ha : Repr p a x) (hb : Repr p b y) :
    limbs.mont_mul a b m.p m.ninv ⦃ c => Repr p c (x * y % p) ⦄ := by
  have := mul_spec h ha hb; unfold mont.mul at this; exact this

theorem repr_mod {N : Usize} {p : Nat} {a : Std.Array U64 N} {x : Nat} (ha : Repr p a x) :
    Repr p a (x % p) := by rw [Nat.mod_eq_of_lt ha.2]; exact ha

/-- $x$ is a nonzero square: jam-lean's `isSquare x p` (Euler's criterion), for `half` $= (p-1)/2$. -/
@[step] theorem is_square_spec {N : Usize} {m : mont.Modulus N} {p : Nat} (h : ModOk m p)
    (hp1 : 1 < p) {a : Std.Array U64 N} {x : Nat} (ha : Repr p a x) (half : Std.Array U64 N)
    (hhalf : limbsVal half.val = (p - 1) / 2) :
    mont.is_square m a half ⦃ b => b = JamCrypto.Modular.isSquare x p ⦄ := by
  unfold mont.is_square
  step with pow_spec h hp1 ha half as ⟨c, hc⟩
  step as ⟨b, hb⟩
  rw [hb, Spec.CryptoField.isSquare_eq, ← hhalf]
  rw [show (decide (c = m.r1)) = decide (x ^ limbsVal half.val % p = 1) from by
    simp only [decide_eq_decide]; exact repr_eq_iff h hc (repr_one h hp1)]
  by_cases hh : x ^ limbsVal half.val % p = 1 <;> simp [hh]

theorem sq_n_spec {N : Usize} {m : mont.Modulus N} {p : Nat} (h : ModOk m p)
    (k j : U32) (b : Std.Array U64 N) (v : Nat) (hb : Repr p b v) (hj : j.val ≤ k.val) :
    mont.sq_n_loop m k b j ⦃ r => Repr p r (v ^ (2 ^ (k.val - j.val)) % p) ⦄ := by
  unfold mont.sq_n_loop
  split
  · step with mont_mul_repr h hb hb as ⟨b1, hb1⟩
    step as ⟨j1, hj1⟩
    step with sq_n_spec h k j1 b1 _ hb1 (by scalar_tac) as ⟨r, hr⟩
    convert hr using 1
    apply mod_eq_of_zmod
    have hk : k.val - j.val = (k.val - j1.val) + 1 := by scalar_tac
    rw [hk, Nat.pow_succ, Nat.mul_comm, pow_mul]
    push_cast [ZMod.natCast_mod]; ring
  · have : k.val - j.val = 0 := by scalar_tac
    simp only [WP.spec_ok, this, pow_zero, pow_one]
    exact repr_mod hb
termination_by k.val - j.val
decreasing_by scalar_decr_tac

theorem ts_order_spec {N : Usize} {m : mont.Modulus N} {p : Nat} (h : ModOk m p) (hp1 : 1 < p)
    (mm i : U32) (u2 : Std.Array U64 N) (w : Nat) (hu : Repr p u2 w) (hi : i.val ≤ mm.val) :
    mont.ts_order_loop m mm i u2 ⦃ r =>
      r.val = (Spec.CryptoField.untilLoop (fun x => x.2 == 1) (fun x => (x.1 + 1, x.2 * x.2 % p))
        (mm.val - i.val) (i.val, w)).1 ⦄ := by
  unfold mont.ts_order_loop
  split
  · step as ⟨b, hb⟩
    have hb' : b = decide (w = 1) := by
      rw [hb]; simp only [decide_eq_decide]; exact repr_eq_iff h hu (repr_one h hp1)
    have hk : mm.val - i.val = (mm.val - i.val - 1) + 1 := by scalar_tac
    by_cases hw : w = 1
    · simp only [hb', hw, decide_true, ↓reduceIte, WP.spec_ok]
      rw [hk, Spec.CryptoField.untilLoop]; simp
    · simp only [hb', hw, decide_false, ↓reduceIte, Bool.false_eq_true]
      step with mont_mul_repr h hu hu as ⟨u21, hu21⟩
      step as ⟨i1, hi1⟩
      step with ts_order_spec h hp1 mm i1 u21 _ hu21 (by scalar_tac) as ⟨r, hr⟩
      rw [hr, hk]
      simp only [Spec.CryptoField.untilLoop, beq_iff_eq, hw, ↓reduceIte, hi1]
      congr 2
  · have : mm.val - i.val = 0 := by scalar_tac
    simp only [WP.spec_ok, this, Spec.CryptoField.untilLoop]
    omega
termination_by mm.val - i.val
decreasing_by clear hk; scalar_tac

theorem untilLoop_fst_le (p k i w : Nat) :
    (Spec.CryptoField.untilLoop (fun x => x.2 == 1) (fun x => (x.1 + 1, x.2 * x.2 % p)) k (i, w)).1
      ≤ i + k := by
  induction k generalizing i w with
  | zero => simp [Spec.CryptoField.untilLoop]
  | succ k ih =>
    simp only [Spec.CryptoField.untilLoop]
    split
    · omega
    · have := ih (i + 1) (w * w % p); omega

theorem ts_exp_spec (mm1 i i1 : U32) (hi1 : i1.val = i.val + 1) (hile : i.val ≤ mm1.val) :
    (if mm1 > i1 then (do let i2 ← mm1 - i; i2 - 1#u32) else ok 0#u32) ⦃ e =>
      e.val = mm1.val - i.val - 1 ⦄ := by
  split
  · step*
  · simp only [WP.spec_ok]; scalar_tac

theorem sqrt_ts_loop_spec {N : Usize} {m : mont.Modulus N} {p : Nat} (h : ModOk m p) (hp1 : 1 < p)
    (S mm1 : U32) (c u r : Std.Array U64 N) (k : U32) (cv uv rv : Nat)
    (hc : Repr p c cv) (hu : Repr p u uv) (hr : Repr p r rv) (hk : k.val ≤ S.val)
    (hm : mm1.val ≤ S.val) (hS : S.val < 2 ^ 32 - 1) :
    mont.sqrt_ts_loop m S mm1 c u r k ⦃ res => res.1 = m ∧
      Repr p res.2 (Spec.CryptoField.untilLoop (fun st => st.2.2.1 == 1) (Spec.CryptoField.tsStep p)
        (S.val - k.val) (mm1.val, cv, uv, rv)).2.2.2 ⦄ := by
  unfold mont.sqrt_ts_loop
  split
  · have hk1 : S.val - k.val = (S.val - k.val - 1) + 1 := by scalar_tac
    step as ⟨b, hb⟩
    have hb' : b = decide (uv = 1) := by
      rw [hb]; simp only [decide_eq_decide]; exact repr_eq_iff h hu (repr_one h hp1)
    by_cases hu1 : uv = 1
    · simp only [hb', hu1, decide_true, ↓reduceIte, WP.spec_ok]
      rw [hk1, Spec.CryptoField.untilLoop]
      simp only [beq_self_eq_true, ↓reduceIte]
      exact ⟨trivial, hr⟩
    · simp only [hb', hu1, decide_false, ↓reduceIte, Bool.false_eq_true]
      unfold mont.ts_order
      step with ts_order_spec h hp1 mm1 0#u32 u uv hu (by simp) as ⟨i, hi⟩
      have hile : i.val ≤ mm1.val := by
        rw [hi]; have := untilLoop_fst_le p (mm1.val - 0) 0 uv; simp at this ⊢; omega
      step as ⟨i1, hi1⟩
      step with ts_exp_spec mm1 i i1 hi1 hile as ⟨e, he2⟩
      unfold mont.sq_n
      step with sq_n_spec h e 0#u32 c cv hc (by simp) as ⟨b1, hb1⟩
      step with mont_mul_repr h hb1 hb1 as ⟨c1, hc1⟩
      step with mont_mul_repr h hu hc1 as ⟨u1, hu1'⟩
      step with mont_mul_repr h hr hb1 as ⟨r1, hr1⟩
      step as ⟨k1, hk1'⟩
      step with sqrt_ts_loop_spec h hp1 S i c1 u1 r1 k1 _ _ _ hc1 hu1' hr1 (by scalar_tac) (by omega) hS
        as ⟨res, hres1, hres2⟩
      refine ⟨hres1, ?_⟩
      rw [hk1, Spec.CryptoField.untilLoop]
      simp only [beq_iff_eq, hu1, ↓reduceIte]
      have hS1 : S.val - k.val - 1 = S.val - k1.val := by clear hk1; scalar_tac
      rw [hS1]
      simp only [Nat.sub_zero] at hi
      have hstep : Spec.CryptoField.tsStep p (mm1.val, cv, uv, rv) =
          (i.val, cv ^ 2 ^ e.val % p * (cv ^ 2 ^ e.val % p) % p,
            uv * (cv ^ 2 ^ e.val % p * (cv ^ 2 ^ e.val % p) % p) % p, rv * (cv ^ 2 ^ e.val % p) % p) := by
        simp only [Spec.CryptoField.tsStep, Spec.CryptoField.tsInner]
        rw [← hi, he2]
      rw [hstep]
      simpa using hres2
  · have : S.val - k.val = 0 := by scalar_tac
    simp only [WP.spec_ok, this, Spec.CryptoField.untilLoop]
    exact ⟨trivial, hr⟩
termination_by S.val - k.val
decreasing_by clear hk1; scalar_tac

/-- A Rust optional element and a jam-lean optional value agree: both absent, or the element
    represents the value. -/
def OptRepr {N : Usize} (p : Nat) (o : Option (Std.Array U64 N)) (v : Option Nat) : Prop :=
  match o, v with
  | none, none => True
  | some a, some y => Repr p a y
  | _, _ => False

/-- **Square root**: the Rust Tonelli–Shanks returns what jam-lean's `sqrtTS p s t z x` returns. -/
theorem sqrt_ts_spec {N : Usize} {m : mont.Modulus N} {p : Nat} (h : ModOk m p) (hp1 : 1 < p)
    (ts : mont.TsParams N) (t z : Nat) (hS : ts.s.val < 2 ^ 32 - 1)
    (ht : limbsVal ts.t.val = t) (ht1h : limbsVal ts.t1h.val = (t + 1) / 2)
    (hhalf : limbsVal ts.half.val = (p - 1) / 2) (hz : Repr p ts.z z)
    {n : Std.Array U64 N} {x : Nat} (hn : Repr p n x) :
    mont.sqrt_ts m ts n ⦃ o => OptRepr p o (JamCrypto.Modular.sqrtTS p ts.s.val t z x) ⦄ := by
  unfold mont.sqrt_ts
  rw [Spec.CryptoField.sqrtTS_eq, Nat.mod_eq_of_lt hn.2]
  step with is_zero_spec h hn as ⟨b, hb⟩
  by_cases hx : x = 0
  · simp only [hb, hx, decide_true, ↓reduceIte, WP.spec_ok, OptRepr]
    exact repr_zero h.pos
  · simp only [hb, hx, decide_false, ↓reduceIte, Bool.false_eq_true]
    step with is_square_spec h hp1 hn ts.half hhalf as ⟨b1, hb1⟩
    by_cases hsq : JamCrypto.Modular.isSquare x p = true
    · simp only [hb1, hsq, ↓reduceIte, Bool.true_eq_false]
      step with pow_spec h hp1 hz ts.t as ⟨c, hc⟩
      step with pow_spec h hp1 hn ts.t as ⟨u, hu⟩
      step with pow_spec h hp1 hn ts.t1h as ⟨r, hr⟩
      rw [ht] at hc hu
      rw [ht1h] at hr
      step with sqrt_ts_loop_spec h hp1 ts.s ts.s c u r 0#u32 _ _ _ hc hu hr (by simp) (le_refl _) hS
        as ⟨m1, r1, hm1, hr1⟩
      simp only [Nat.sub_zero] at hr1
      subst hm1
      step with mont_mul_repr h hr1 hr1 as ⟨a, ha⟩
      step as ⟨b2, hb2⟩
      generalize Spec.CryptoField.untilLoop _ _ _ _ = st at hr1 ha ⊢
      have hb2' : b2 = decide (st.2.2.2 * st.2.2.2 % p = x) := by
        rw [hb2]; simp only [decide_eq_decide]; exact repr_eq_iff h ha hn
      by_cases hfin : st.2.2.2 * st.2.2.2 % p = x
      · simp only [hb2', hfin, decide_true, ↓reduceIte, WP.spec_ok, OptRepr]; exact hr1
      · simp only [hb2', hfin, decide_false, ↓reduceIte, WP.spec_ok, OptRepr, Bool.false_eq_true]
    · have hsq' : JamCrypto.Modular.isSquare x p = false := by simpa using hsq
      simp only [hb1, hsq', ↓reduceIte, WP.spec_ok, OptRepr, Bool.false_eq_true]

end Refines.JamCryptoField
