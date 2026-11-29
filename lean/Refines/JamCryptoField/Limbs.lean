import Generated.JamCryptoField.Funs
import Bridge.CryptoField
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ClearExcept

/-! # Limb arithmetic of `crates/jam-crypto-field` (`limbs.rs`)

Each function, as translated by Aeneas, returns without panicking and computes the stated
equation on `Bridge.limbsVal`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamCryptoField

open jam_crypto_field Bridge

@[step] theorem adc_spec (a b c : U64) :
    limbs.adc a b c ⦃ r => r.1.val + 2 ^ 64 * r.2.val = a.val + b.val + c.val ∧ r.2.val ≤ 2 ⦄ := by
  unfold limbs.adc
  step*
  simp only [i4_post, i6_post, UScalar.cast_val_eq, UScalarTy.numBits, i5_post, Nat.shiftRight_eq_div_pow,
    t_post, i2_post, i_post, i1_post, i3_post] 
  have ha : a.val < 2 ^ 64 := by scalar_tac
  have hb : b.val < 2 ^ 64 := by scalar_tac
  have hc : c.val < 2 ^ 64 := by scalar_tac
  have h1 : a.val % 2 ^ 128 = a.val := Nat.mod_eq_of_lt (by omega)
  have h2 : b.val % 2 ^ 128 = b.val := Nat.mod_eq_of_lt (by omega)
  have h3 : c.val % 2 ^ 128 = c.val := Nat.mod_eq_of_lt (by omega)
  simp only [h1, h2, h3]
  omega


/-! ## List helpers -/

theorem limbsVal_take_succ_set (r : List U64) (i : Nat) (x : U64) (hi : i < r.length) :
    limbsVal ((r.set i x).take (i + 1)) = limbsVal (r.take i) + 2 ^ (64 * i) * x.val := by
  rw [List.take_add_one, List.getElem?_set_self hi, List.take_set_of_le (by omega)]
  simp [limbsVal_append, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]

theorem limbsVal_drop (l : List U64) (i : Nat) (hi : i < l.length) :
    limbsVal (l.drop i) = l[i].val + 2 ^ 64 * limbsVal (l.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons hi]; rfl

theorem pow_step (i : Nat) : (2 : Nat) ^ (64 * (i + 1)) = 2 ^ (64 * i) * 2 ^ 64 := by
  rw [← Nat.pow_add]; ring_nf

/-! ## add_n -/

theorem add_n_loop_spec {N : Usize} (a b r : Std.Array U64 N) (c : U64) (i : Usize)
    (hi : i.val ≤ N.val) (hc : c.val ≤ 1) :
    limbs.add_n_loop a b r c i ⦃ res =>
      limbsVal res.1.val + 2 ^ (64 * N.val) * res.2.val =
        limbsVal (r.val.take i.val) +
          2 ^ (64 * i.val) * (limbsVal (a.val.drop i.val) + limbsVal (b.val.drop i.val) + c.val) ∧
      res.2.val ≤ 1 ⦄ := by
  unfold limbs.add_n_loop
  split
  · step*
    have hiN : i.val < N.val := by scalar_tac
    have hr : i.val < r.val.length := by simp; exact hiN
    refine ⟨?_, res_post1⟩
    rw [res_post, a1_post, Std.Array.set_val_eq, i3_post, limbsVal_take_succ_set _ _ _ hr,
      limbsVal_drop a.val i.val (by simp; exact hiN), limbsVal_drop b.val i.val (by simp; exact hiN),
      pow_step, ← i1_post, ← i2_post]
    have := congrArg (2 ^ (64 * i.val) * ·) lo_post
    generalize 2 ^ (64 * i.val) = P at *
    generalize (2 : Nat) ^ 64 = K at *
    nlinarith
  · have hN : i.val = N.val := by scalar_tac
    simp only [hN]
    simp [List.take_of_length_le]
    exact hc
termination_by N.val - i.val
decreasing_by scalar_decr_tac


@[step] theorem add_n_spec {N : Usize} (a b : Std.Array U64 N) :
    limbs.add_n a b ⦃ res =>
      limbsVal res.1.val + 2 ^ (64 * N.val) * res.2.val = limbsVal a.val + limbsVal b.val ∧
      res.2.val ≤ 1 ⦄ := by
  unfold limbs.add_n
  step with add_n_loop_spec a b (Std.Array.repeat N 0#u64) 0#u64 0#usize (by simp) (by simp)
  simp_all

/-! ## sub_n -/

@[step] theorem sbb_spec (a b w : U64) (hw : w.val ≤ 1) :
    limbs.sbb a b w ⦃ r => r.1.val + b.val + w.val = a.val + 2 ^ 64 * r.2.val ∧ r.2.val ≤ 1 ⦄ := by
  unfold limbs.sbb
  have ha : a.val < 2 ^ 64 := by scalar_tac
  have hb : b.val < 2 ^ 64 := by scalar_tac
  have h1 : a.val % 2 ^ 128 = a.val := Nat.mod_eq_of_lt (by omega)
  have h2 : b.val % 2 ^ 128 = b.val := Nat.mod_eq_of_lt (by omega)
  have h3 : w.val % 2 ^ 128 = w.val := Nat.mod_eq_of_lt (by omega)
  step*

theorem sub_n_loop_spec {N : Usize} (a b r : Std.Array U64 N) (w : U64) (i : Usize)
    (hi : i.val ≤ N.val) (hw : w.val ≤ 1) :
    limbs.sub_n_loop a b r w i ⦃ res =>
      limbsVal res.1.val + 2 ^ (64 * i.val) * (limbsVal (b.val.drop i.val) + w.val) =
        limbsVal (r.val.take i.val) + 2 ^ (64 * i.val) * limbsVal (a.val.drop i.val) +
          2 ^ (64 * N.val) * res.2.val ∧
      res.2.val ≤ 1 ⦄ := by
  unfold limbs.sub_n_loop
  split
  · step*
    have hiN : i.val < N.val := by scalar_tac
    have hr : i.val < r.val.length := by simp; exact hiN
    refine ⟨?_, res_post1⟩
    rw [a1_post, Std.Array.set_val_eq, i3_post, limbsVal_take_succ_set _ _ _ hr] at res_post
    rw [limbsVal_drop a.val i.val (by simp; exact hiN), limbsVal_drop b.val i.val (by simp; exact hiN),
      ← i1_post, ← i2_post]
    rw [pow_step] at res_post
    have := congrArg (2 ^ (64 * i.val) * ·) lo_post
    generalize 2 ^ (64 * i.val) = P at *
    generalize (2 : Nat) ^ 64 = K at *
    nlinarith
  · have hN : i.val = N.val := by scalar_tac
    simp only [hN]
    simp [List.take_of_length_le]
    exact hw
termination_by N.val - i.val
decreasing_by scalar_decr_tac

@[step] theorem sub_n_spec {N : Usize} (a b : Std.Array U64 N) :
    limbs.sub_n a b ⦃ res =>
      limbsVal res.1.val + limbsVal b.val = limbsVal a.val + 2 ^ (64 * N.val) * res.2.val ∧
      res.2.val ≤ 1 ⦄ := by
  unfold limbs.sub_n
  step with sub_n_loop_spec a b (Std.Array.repeat N 0#u64) 0#u64 0#usize (by simp) (by simp)
  simp_all

/-- The borrow of `sub_n` is 1 exactly when $a < b$. -/
theorem sub_n_borrow {N : Usize} {a b d : Std.Array U64 N} {w : U64}
    (h : limbsVal d.val + limbsVal b.val = limbsVal a.val + 2 ^ (64 * N.val) * w.val)
    (hw : w.val ≤ 1) : (w.val = 1 ↔ limbsVal a.val < limbsVal b.val) := by
  have hd := limbsVal_lt d.val
  have ha := limbsVal_lt a.val
  simp only [Std.Array.property] at hd ha
  constructor
  · intro h1; rw [h1] at h; omega
  · intro h1
    rcases Nat.lt_or_ge w.val 1 with h2 | h2
    · have : w.val = 0 := by omega
      rw [this] at h; omega
    · omega


/-! ## The Montgomery product -/

@[step] theorem mac_spec (acc a b c : U64) :
    limbs.mac acc a b c ⦃ r => r.1.val + 2 ^ 64 * r.2.val = acc.val + a.val * b.val + c.val ⦄ := by
  unfold limbs.mac
  have ha : a.val < 2 ^ 64 := by scalar_tac
  have hb : b.val < 2 ^ 64 := by scalar_tac
  have hc : c.val < 2 ^ 64 := by scalar_tac
  have hacc : acc.val < 2 ^ 64 := by scalar_tac
  have hab : a.val * b.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h0 : acc.val % 2 ^ 128 = acc.val := Nat.mod_eq_of_lt (by omega)
  have h1 : a.val % 2 ^ 128 = a.val := Nat.mod_eq_of_lt (by omega)
  have h2 : b.val % 2 ^ 128 = b.val := Nat.mod_eq_of_lt (by omega)
  have h3 : c.val % 2 ^ 128 = c.val := Nat.mod_eq_of_lt (by omega)
  step*

theorem limbsVal_drop_set (l : List U64) (i j : Nat) (x : U64) (h : i < j) :
    (l.set i x).drop j = l.drop j := by
  rw [List.drop_set]; simp [show ¬ j ≤ i by omega]

theorem mul_row_loop_spec {N : Usize} (ai : U64) (b t : Std.Array U64 N) (c : U64) (j : Usize)
    (hj : j.val ≤ N.val) :
    limbs.mul_row_loop ai b t c j ⦃ res =>
      limbsVal res.1.val + 2 ^ (64 * N.val) * res.2.val =
        limbsVal (t.val.take j.val) +
          2 ^ (64 * j.val) * (limbsVal (t.val.drop j.val) + ai.val * limbsVal (b.val.drop j.val) + c.val) ⦄ := by
  unfold limbs.mul_row_loop
  split
  · step*
    have hjN : j.val < N.val := by scalar_tac
    have hr : j.val < t.val.length := by simp; exact hjN
    rw [res_post, a_post, Std.Array.set_val_eq, j1_post, limbsVal_take_succ_set _ _ _ hr,
      limbsVal_drop_set _ _ _ _ (by omega),
      limbsVal_drop t.val j.val hr, limbsVal_drop b.val j.val (by simp; exact hjN),
      pow_step, ← i_post, ← i1_post]
    have := congrArg (2 ^ (64 * j.val) * ·) lo_post
    generalize 2 ^ (64 * j.val) = P at *
    generalize (2 : Nat) ^ 64 = K at *
    nlinarith
  · have hN : j.val = N.val := by scalar_tac
    simp only [hN]
    simp [List.take_of_length_le]
termination_by N.val - j.val
decreasing_by scalar_decr_tac

@[step] theorem mul_row_spec {N : Usize} (t : Std.Array U64 N) (tn ai : U64) (b : Std.Array U64 N) :
    limbs.mul_row t tn ai b ⦃ res =>
      limbsVal res.1.val + 2 ^ (64 * N.val) * (res.2.1.val + 2 ^ 64 * res.2.2.val) =
        limbsVal t.val + 2 ^ (64 * N.val) * tn.val + ai.val * limbsVal b.val ⦄ := by
  unfold limbs.mul_row
  step with mul_row_loop_spec ai b t 0#u64 0#usize (by simp)
  step*
  simp only [List.take_zero, limbsVal_nil, Nat.mul_zero, pow_zero, List.drop_zero, Nat.one_mul,
    Nat.add_zero, Nat.zero_add] at t1_post tn0_post
  rw [tn0_post]
  linarith


theorem red_loop_spec {N : Usize} (m : U64) (p t : Std.Array U64 N) (c : U64) (j : Usize)
    (hj1 : 1 ≤ j.val) (hj : j.val ≤ N.val) :
    limbs.red_loop_loop m p t c j ⦃ res =>
      limbsVal (res.1.val.take (N.val - 1)) + 2 ^ (64 * (N.val - 1)) * res.2.val =
        limbsVal (t.val.take (j.val - 1)) +
          2 ^ (64 * (j.val - 1)) * (limbsVal (t.val.drop j.val) + m.val * limbsVal (p.val.drop j.val) + c.val) ⦄ := by
  unfold limbs.red_loop_loop
  split
  · step*
    have hjN : j.val < N.val := by scalar_tac
    rw [res_post, a_post, Std.Array.set_val_eq, j1_post, i2_post, i_post, i1_post] at *
    obtain ⟨k, hk⟩ : ∃ k, j.val = k + 1 := ⟨j.val - 1, by omega⟩
    simp only [hk, Nat.add_sub_cancel] at *
    have hr : k < t.val.length := by simp; omega
    have hr' : k + 1 < t.val.length := by simp; omega
    rw [limbsVal_take_succ_set _ _ _ hr, limbsVal_drop_set _ _ _ _ (by omega),
      limbsVal_drop t.val (k + 1) hr', limbsVal_drop p.val (k + 1) (by simp; omega), pow_step]
    have := congrArg (2 ^ (64 * k) * ·) lo_post
    generalize 2 ^ (64 * k) = P at *
    generalize (2 : Nat) ^ 64 = K at *
    nlinarith
  · have hN : j.val = N.val := by scalar_tac
    simp only [hN]
    simp [List.drop_of_length_le]
termination_by N.val - j.val
decreasing_by scalar_decr_tac

theorem limbsVal_set_last (l : List U64) (n : Nat) (x : U64) (h : l.length = n + 1) :
    limbsVal (l.set n x) = limbsVal (l.take n) + 2 ^ (64 * n) * x.val := by
  have : l.set n x = (l.set n x).take (n + 1) := by
    rw [List.take_of_length_le]; simp [h]
  rw [this, limbsVal_take_succ_set _ _ _ (by omega)]

/-- One reduction row: with $m < 2^{64}$ chosen so that $t + m p \equiv 0 \pmod{2^{64}}$, the row
    returns $(t + m p) / 2^{64}$. The bound makes the top limb at most 1. -/
@[step] theorem red_row_spec {N : Usize} (t : Std.Array U64 N) (tn tn1 : U64) (p : Std.Array U64 N)
    (ninv : U64) (hN : 0 < N.val) (hninv : (p.val[0]!.val * ninv.val + 1) % 2 ^ 64 = 0)
    (hV : limbsVal t.val + 2 ^ (64 * N.val) * (tn.val + 2 ^ 64 * tn1.val) + 2 ^ 64 * limbsVal p.val
      ≤ 2 * 2 ^ 64 * 2 ^ (64 * N.val)) :
    limbs.red_row t tn tn1 p ninv ⦃ res => ∃ m : Nat, m < 2 ^ 64 ∧
      2 ^ 64 * (limbsVal res.1.val + 2 ^ (64 * N.val) * res.2.val) =
        limbsVal t.val + 2 ^ (64 * N.val) * (tn.val + 2 ^ 64 * tn1.val) + m * limbsVal p.val ∧
      res.2.val ≤ 1 ⦄ := by
  unfold limbs.red_row
  have hlen : t.val.length = N.val := by simp
  have hplen : p.val.length = N.val := by simp
  step as ⟨i, i_post⟩
  step as ⟨m, m_post⟩
  step as ⟨i1, i1_post⟩
  step with mac_spec as ⟨lo0, c0, hmac⟩
  unfold limbs.red_loop
  step with red_loop_spec m p t c0 1#usize (by simp) (by simp; omega) as ⟨t1, c, hloop⟩
  step as ⟨lo, hi, hadc, hadc2⟩
  step as ⟨i2, i2_post⟩
  step as ⟨t11, t11_post⟩
  -- the low limb of t₀ + m p₀ vanishes
  have hm : m.val = i.val * ninv.val % 2 ^ 64 := by rw [m_post]; simp [U64.size, U64.numBits]
  have hp0 : p.val[0]!.val = i1.val := by rw [i1_post]; simp [getElem!_pos, hplen, hN]
  rw [hp0] at hninv
  have hdiv : 2 ^ 64 ∣ i.val + m.val * i1.val := by
    obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero hninv
    have e1 := Nat.div_add_mod (i.val * ninv.val) (2 ^ 64)
    rw [← hm] at e1
    have : i.val + m.val * i1.val + 2 ^ 64 * ((i.val * ninv.val / 2 ^ 64) * i1.val) =
        2 ^ 64 * (i.val * r) := by
      have h2 : i.val * (i1.val * ninv.val + 1) = i.val * (2 ^ 64 * r) := by rw [hr]
      nlinarith
    exact (Nat.dvd_add_left (Dvd.intro _ rfl)).mp (this ▸ Dvd.intro _ rfl)
  have hlo0 : lo0.val = 0 := by
    have h1 : 2 ^ 64 ∣ lo0.val + 2 ^ 64 * c0.val := by rw [hmac]; simpa using hdiv
    have h2 : 2 ^ 64 ∣ lo0.val := (Nat.dvd_add_left (Dvd.intro _ rfl)).mp h1
    have h3 : lo0.val < 2 ^ 64 := by scalar_tac
    exact Nat.eq_zero_of_dvd_of_lt h2 h3
  -- the value identity
  have hi0 : i.val = (t.val)[0]!.val := by rw [i_post]; simp [getElem!_pos, hlen, hN]
  have ht := limbsVal_drop t.val 0 (by omega)
  have hpp := limbsVal_drop p.val 0 (by omega)
  simp only [List.drop_zero, Nat.zero_add] at ht hpp
  rw [← i_post] at ht
  rw [← i1_post] at hpp
  simp only [Nat.sub_self, List.take_zero, limbsVal_nil, Nat.mul_zero, pow_zero, Nat.one_mul,
    Nat.zero_add] at hloop
  have hW : (2 : Nat) ^ (64 * N.val) = 2 ^ (64 * (N.val - 1)) * 2 ^ 64 := by
    rw [← Nat.pow_add]; congr 1; omega
  have ht11 : limbsVal t11.val = limbsVal (t1.val.take (N.val - 1)) + 2 ^ (64 * (N.val - 1)) * lo.val := by
    rw [t11_post, Std.Array.set_val_eq, i2_post]
    exact limbsVal_set_last _ _ _ (by simp; omega)
  have hm64 : m.val < 2 ^ 64 := by scalar_tac
  have hi1pos : 0 < i1.val := by
    rcases Nat.eq_zero_or_pos i1.val with h | h
    · rw [h] at hninv; simp at hninv
    · exact h
  have hkey : 2 ^ 64 * (limbsVal t11.val + 2 ^ (64 * N.val) * (tn1.val + hi.val)) =
      limbsVal t.val + 2 ^ (64 * N.val) * (tn.val + 2 ^ 64 * tn1.val) + m.val * limbsVal p.val := by
    rw [ht11, ht, hpp, hW]
    rw [hlo0] at hmac
    generalize limbsVal (t1.val.take (N.val - 1)) = A at *
    generalize 2 ^ (64 * (N.val - 1)) = Wm at *
    generalize (2 : Nat) ^ 64 = K at *
    zify at *
    linear_combination K * hloop + K * Wm * hadc + hmac
  have hbound : tn1.val + hi.val ≤ 1 := by
    have hpv : 1 ≤ limbsVal p.val := by rw [hpp]; omega
    have h1 : (m.val + 1) * limbsVal p.val ≤ 2 ^ 64 * limbsVal p.val :=
      Nat.mul_le_mul_right _ hm64
    clear * - hkey hV h1 hpv
    generalize limbsVal t11.val = X at *
    generalize limbsVal p.val = P at *
    generalize limbsVal t.val = T at *
    generalize 2 ^ (64 * N.val) = W at *
    generalize (2 : Nat) ^ 64 = K at *
    generalize tn1.val + hi.val = S at *
    by_contra hc
    have hS : 2 ≤ S := by omega
    have h2 : K * (W * 2) ≤ K * (W * S) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hS)
    nlinarith
  step as ⟨i3, i3_post⟩
  refine ⟨m.val, hm64, ?_, by omega⟩
  simp only [i3_post]
  exact hkey

/-- The CIOS loop: after rows $i..N-1$, $2^{64(N-i)} T' = T + a_{i..} \cdot b + M p$ and $T' < 2p$,
    where $T$ is `t` plus `tn` at weight $2^{64N}$. -/
theorem mont_mul_loop_spec {N : Usize} (a b p : Std.Array U64 N) (ninv : U64)
    (t : Std.Array U64 N) (tn : U64) (i : Usize)
    (hN : 0 < N.val) (hninv : (p.val[0]!.val * ninv.val + 1) % 2 ^ 64 = 0)
    (hp : 2 * limbsVal p.val < 2 ^ (64 * N.val)) (hb : limbsVal b.val < limbsVal p.val)
    (hi : i.val ≤ N.val) (hT : limbsVal t.val + 2 ^ (64 * N.val) * tn.val < 2 * limbsVal p.val) :
    limbs.mont_mul_loop a b p ninv t tn i ⦃ res =>
      limbsVal res.1.val + 2 ^ (64 * N.val) * res.2.val < 2 * limbsVal p.val ∧
      ∃ M : Nat, 2 ^ (64 * (N.val - i.val)) * (limbsVal res.1.val + 2 ^ (64 * N.val) * res.2.val) =
        limbsVal t.val + 2 ^ (64 * N.val) * tn.val + limbsVal (a.val.drop i.val) * limbsVal b.val +
          M * limbsVal p.val ⦄ := by
  unfold limbs.mont_mul_loop
  split
  · have hiN : i.val < N.val := by scalar_tac
    step as ⟨ai, ai_post⟩
    step as ⟨t1, tn0, tn1, hrow⟩
    have hai : ai.val ≤ 2 ^ 64 - 1 := by scalar_tac
    have haib : ai.val * limbsVal b.val ≤ (2 ^ 64 - 1) * limbsVal p.val :=
      Nat.mul_le_mul hai (Nat.le_of_lt hb)
    have hV : limbsVal t1.val + 2 ^ (64 * N.val) * (tn0.val + 2 ^ 64 * tn1.val) +
        2 ^ 64 * limbsVal p.val ≤ 2 * 2 ^ 64 * 2 ^ (64 * N.val) := by
      rw [hrow]
      clear * - hT haib hp
      generalize limbsVal p.val = P at *
      generalize 2 ^ (64 * N.val) = W at *
      generalize ai.val * limbsVal b.val = X at *
      generalize limbsVal t.val + W * tn.val = T at *
      have : (2 : Nat) ^ 64 ≥ 1 := Nat.one_le_two_pow
      generalize (2 : Nat) ^ 64 = K at *
      have h1 : (K - 1) * P + P = K * P := by
        rw [Nat.sub_mul, Nat.one_mul]; have : P ≤ K * P := Nat.le_mul_of_pos_left P (by omega); omega
      nlinarith
    step with red_row_spec t1 tn0 tn1 p ninv hN hninv hV as ⟨t2, tn2, m, hm, hred, htn2⟩
    step as ⟨i2, i2_post⟩
    have hT2 : limbsVal t2.val + 2 ^ (64 * N.val) * tn2.val < 2 * limbsVal p.val := by
      have hm' : m * limbsVal p.val ≤ (2 ^ 64 - 1) * limbsVal p.val :=
        Nat.mul_le_mul_right _ (by omega)
      rw [hrow] at hred
      clear * - hred hT haib hm'
      generalize limbsVal p.val = P at *
      generalize ai.val * limbsVal b.val = X at *
      generalize limbsVal t2.val + 2 ^ (64 * N.val) * tn2.val = T2 at *
      generalize limbsVal t.val + 2 ^ (64 * N.val) * tn.val = T at *
      have : (2 : Nat) ^ 64 ≥ 1 := Nat.one_le_two_pow
      generalize (2 : Nat) ^ 64 = K at *
      have h1 : (K - 1) * P + P = K * P := by
        rw [Nat.sub_mul, Nat.one_mul]; have : P ≤ K * P := Nat.le_mul_of_pos_left P (by omega); omega
      nlinarith
    step with mont_mul_loop_spec a b p ninv t2 tn2 i2 hN hninv hp hb (by scalar_tac) hT2
      as ⟨res, hres1, M, hM⟩
    refine ⟨hres1, m + 2 ^ 64 * M, ?_⟩
    have hk : N.val - i.val = (N.val - i2.val) + 1 := by scalar_tac
    rw [hk, pow_step, Nat.mul_comm (2 ^ (64 * (N.val - i2.val))), Nat.mul_assoc, hM, i2_post]
    rw [limbsVal_drop a.val i.val (by simp; exact hiN), ← ai_post]
    rw [hrow] at hred
    generalize limbsVal p.val = P at *
    generalize limbsVal b.val = B at *
    generalize limbsVal (a.val.drop (i.val + 1)) = A at *
    generalize limbsVal t.val + 2 ^ (64 * N.val) * tn.val = T at *
    generalize (2 : Nat) ^ 64 = K at *
    zify at *
    linear_combination hred
  · have hN' : i.val = N.val := by scalar_tac
    simp [hN', List.drop_of_length_le]
    exact hT
termination_by N.val - i.val
decreasing_by scalar_decr_tac

/-- **The Montgomery product.** For $b < p$, $2p < 2^{64N}$ and $p_0 \cdot n' \equiv -1 \pmod{2^{64}}$,
    `mont_mul a b p ninv` returns $c < p$ with $c \cdot 2^{64N} \equiv a \cdot b \pmod p$. -/
@[step] theorem mont_mul_spec {N : Usize} (a b p : Std.Array U64 N) (ninv : U64)
    (hN : 0 < N.val) (hninv : (p.val[0]!.val * ninv.val + 1) % 2 ^ 64 = 0)
    (hp : 2 * limbsVal p.val < 2 ^ (64 * N.val)) (hb : limbsVal b.val < limbsVal p.val) :
    limbs.mont_mul a b p ninv ⦃ c =>
      limbsVal c.val < limbsVal p.val ∧
      limbsVal c.val * 2 ^ (64 * N.val) % limbsVal p.val = limbsVal a.val * limbsVal b.val % limbsVal p.val ⦄ := by
  unfold limbs.mont_mul
  have h0 : limbsVal (Std.Array.repeat N 0#u64).val = 0 := by
    simp only [Std.Array.repeat_val]
    generalize N.val = n
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ih]
  step with mont_mul_loop_spec a b p ninv (Std.Array.repeat N 0#u64) 0#u64 0#usize hN hninv hp hb
    (by simp) (by rw [h0]; simp; omega) as ⟨t1, tn, hT, M, hM⟩
  step as ⟨d, w, hd, hw⟩
  simp only [h0, Nat.sub_zero, List.drop_zero, Nat.zero_add, Nat.mul_zero, Nat.add_zero] at hM hT
  have htn : tn.val = 0 := by
    rcases Nat.eq_zero_or_pos tn.val with h | h
    · exact h
    · have : 2 ^ (64 * N.val) ≤ 2 ^ (64 * N.val) * tn.val := Nat.le_mul_of_pos_right _ h
      omega
  rw [htn, Nat.mul_zero, Nat.add_zero] at hT hM
  have hmod1 : limbsVal t1.val * 2 ^ (64 * N.val) % limbsVal p.val =
      limbsVal a.val * limbsVal b.val % limbsVal p.val := by
    rw [Nat.mul_comm, hM, Nat.add_mul_mod_self_right]
  have hmodp : ∀ x, x + limbsVal p.val = limbsVal t1.val →
      x * 2 ^ (64 * N.val) % limbsVal p.val = limbsVal a.val * limbsVal b.val % limbsVal p.val := by
    intro x hx
    rw [← hmod1, ← hx, Nat.add_mul, Nat.mul_comm (limbsVal p.val), Nat.add_mul_mod_self_right]
  have htn1 : tn ≠ 1#u64 := by
    intro h; rw [h] at htn; simp at htn
  simp only [htn1, ↓reduceIte]
  by_cases hw0 : w = 0#u64
  · simp only [hw0, ↓reduceIte]
    have : w.val = 0 := by rw [hw0]; rfl
    rw [this, Nat.mul_zero, Nat.add_zero] at hd
    simp only [WP.spec_ok]
    exact ⟨by omega, hmodp _ hd⟩
  · simp only [hw0, ↓reduceIte]
    have hw1 : w.val = 1 := by
      have : w.val ≠ 0 := fun h => hw0 (UScalar.eq_of_val_eq (by simpa using h))
      omega
    have hlt := (sub_n_borrow hd hw).mp hw1
    simp only [WP.spec_ok]
    exact ⟨hlt, hmod1⟩

/-! ## Modular addition and subtraction, comparisons -/

theorem w_cases {w : U64} (hw : w.val ≤ 1) : (w = 0#u64 ∧ w.val = 0) ∨ (w ≠ 0#u64 ∧ w.val = 1) := by
  rcases Nat.lt_or_ge w.val 1 with h | h
  · left; exact ⟨UScalar.eq_of_val_eq (by simp; omega), by omega⟩
  · right; refine ⟨fun h' => ?_, by omega⟩; rw [h'] at h; simp at h

theorem w_cases1 {w : U64} (hw : w.val ≤ 1) : (w = 1#u64 ∧ w.val = 1) ∨ (w ≠ 1#u64 ∧ w.val = 0) := by
  rcases Nat.lt_or_ge w.val 1 with h | h
  · right; refine ⟨fun h' => ?_, by omega⟩; rw [h'] at h; simp at h
  · left; exact ⟨UScalar.eq_of_val_eq (by simp; omega), by omega⟩

@[step] theorem add_mod_spec {N : Usize} (a b p : Std.Array U64 N)
    (hp : 2 * limbsVal p.val < 2 ^ (64 * N.val))
    (ha : limbsVal a.val < limbsVal p.val) (hb : limbsVal b.val < limbsVal p.val) :
    limbs.add_mod a b p ⦃ r =>
      limbsVal r.val = (limbsVal a.val + limbsVal b.val) % limbsVal p.val ⦄ := by
  unfold limbs.add_mod
  step as ⟨s, c, hs, hc⟩
  step as ⟨d, w, hd, hw⟩
  have hc0 : c.val = 0 := by
    rcases Nat.eq_zero_or_pos c.val with h | h
    · exact h
    · have : 2 ^ (64 * N.val) ≤ 2 ^ (64 * N.val) * c.val := Nat.le_mul_of_pos_right _ h
      omega
  have hc1 : c ≠ 1#u64 := by intro h; rw [h] at hc0; simp at hc0
  rw [hc0, Nat.mul_zero, Nat.add_zero] at hs
  simp only [hc1, ↓reduceIte]
  rcases w_cases hw with ⟨hw0, hwv⟩ | ⟨hw0, hwv⟩
  · simp only [hw0, ↓reduceIte, WP.spec_ok]
    rw [hwv, Nat.mul_zero, Nat.add_zero] at hd
    rw [← hs]
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [hw0, ↓reduceIte, WP.spec_ok]
    have hlt := (sub_n_borrow hd hw).mp hwv
    rw [← hs, Nat.mod_eq_of_lt hlt]

@[step] theorem sub_mod_spec {N : Usize} (a b p : Std.Array U64 N)
    (ha : limbsVal a.val < limbsVal p.val) (hb : limbsVal b.val < limbsVal p.val) :
    limbs.sub_mod a b p ⦃ r =>
      limbsVal r.val = (limbsVal a.val + limbsVal p.val - limbsVal b.val) % limbsVal p.val ⦄ := by
  unfold limbs.sub_mod
  step as ⟨d, w, hd, hw⟩
  rcases w_cases1 hw with ⟨hw1, hwv⟩ | ⟨hw1, hwv⟩
  · simp only [hw1, ↓reduceIte]
    have hlt := (sub_n_borrow hd hw).mp hwv
    step as ⟨s, c, hs, hc⟩
    rw [hwv, Nat.mul_one] at hd
    have hc1 : c.val = 1 := by
      have := limbsVal_lt s.val
      simp only [Std.Array.property] at this
      rcases Nat.lt_or_ge c.val 1 with h | h
      · have : c.val = 0 := by omega
        rw [this] at hs; omega
      · omega
    rw [hc1] at hs
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [hw1, ↓reduceIte, WP.spec_ok]
    rw [hwv, Nat.mul_zero, Nat.add_zero] at hd
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

@[step] theorem lt_n_spec {N : Usize} (a b : Std.Array U64 N) :
    limbs.lt_n a b ⦃ r => r = decide (limbsVal a.val < limbsVal b.val) ⦄ := by
  unfold limbs.lt_n
  step as ⟨d, w, hd, hw⟩
  have := sub_n_borrow hd hw
  rcases w_cases1 hw with ⟨hw1, hwv⟩ | ⟨hw1, hwv⟩
  · simp [hw1, this.mp hwv]
  · have : ¬ limbsVal a.val < limbsVal b.val := fun h => by have := this.mpr h; omega
    simp [hw1, this]

end Refines.JamCryptoField