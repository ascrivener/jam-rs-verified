import Refines.JamCryptoField.Limbs

/-! # Long division and bit operations on limbs (`limbs.rs`)

`shl1_n` ($2a + c$), `bit_n` (bit $i$), `is_zero_n`, `log2_n` (= `Nat.log2`) and `divmod_n`
(shift-and-subtract long division: $\lfloor a/b \rfloor$ and $a \bmod b$), used by the extended
Euclidean inverse (`mont.inv_euclid`). -/

open Aeneas Aeneas.Std Result

namespace Refines.JamCryptoField

open jam_crypto_field Bridge

theorem shl1_n_loop_spec {N : Usize} (a r : Std.Array U64 N) (c : U64) (i : Usize)
    (hi : i.val ≤ N.val) (hc : c.val ≤ 1) :
    limbs.shl1_n_loop a r c i ⦃ res =>
      limbsVal res.1.val + 2 ^ (64 * N.val) * res.2.val =
        limbsVal (r.val.take i.val) + 2 ^ (64 * i.val) * (2 * limbsVal (a.val.drop i.val) + c.val) ∧
      res.2.val ≤ 1 ⦄ := by
  unfold limbs.shl1_n_loop
  split
  · have hiN : i.val < N.val := by scalar_tac
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have hx64 : x.val < 2 ^ 64 := by scalar_tac
    have hyv : y.val = 2 * x.val % 2 ^ 64 := by
      rw [hy, Nat.shiftLeft_eq]; simp [U64.size, U64.numBits]; ring_nf
    have hyeven : y.val % 2 = 0 := by rw [hyv]; omega
    have hyc : y.val + c.val ≤ U64.max := by
      have : y.val < 2 ^ 64 := by rw [hyv]; omega
      simp [U64.max, U64.numBits]; omega
    step as ⟨z, hz⟩
    step as ⟨a1, ha1⟩
    step as ⟨co, hco⟩
    have hcov : co.val = x.val / 2 ^ 63 := by rw [hco, Nat.shiftRight_eq_div_pow]
    step as ⟨i4, hi4⟩
    step with shl1_n_loop_spec a a1 co i4 (by scalar_tac) (by rw [hcov]; omega) as ⟨res, hres, hres2⟩
    refine ⟨?_, hres2⟩
    have hr : i.val < r.val.length := by simp; exact hiN
    rw [hres, ha1, Std.Array.set_val_eq, hi4, limbsVal_take_succ_set _ _ _ hr,
      limbsVal_drop a.val i.val (by simp; exact hiN), pow_step, ← hx, hz, hyv, hcov]
    have key : 2 * x.val % 2 ^ 64 + c.val + 2 ^ 64 * (x.val / 2 ^ 63) = 2 * x.val + c.val := by omega
    have := congrArg (2 ^ (64 * i.val) * ·) key
    generalize 2 ^ (64 * i.val) = P at *
    generalize limbsVal (List.drop (i.val + 1) a.val) = L at *
    nlinarith
  · have hN : i.val = N.val := by scalar_tac
    simp only [hN]
    simp [List.take_of_length_le]
    exact hc
termination_by N.val - i.val
decreasing_by scalar_decr_tac

/-- $2a + c$ for a bit $c$: the low limbs and the bit shifted out. -/
@[step] theorem shl1_n_spec {N : Usize} (a : Std.Array U64 N) (c : U64) (hc : c.val ≤ 1) :
    limbs.shl1_n a c ⦃ res =>
      limbsVal res.1.val + 2 ^ (64 * N.val) * res.2.val = 2 * limbsVal a.val + c.val ∧ res.2.val ≤ 1 ⦄ := by
  unfold limbs.shl1_n
  step with shl1_n_loop_spec a (Std.Array.repeat N 0#u64) c 0#usize (by simp) hc as ⟨res, h1, h2⟩
  exact ⟨by simpa using h1, h2⟩

/-! ## Bits -/

theorem limbsVal_div_pow_mod (l : List U64) (k : Nat) (hk : k < l.length) :
    limbsVal l / 2 ^ (64 * k) % 2 ^ 64 = l[k].val := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x l ih =>
    have hx : x.val < 2 ^ 64 := by scalar_tac
    cases k with
    | zero => simp [limbsVal_cons]
    | succ k =>
      simp only [List.getElem_cons_succ]
      rw [← ih k (by simp at hk; omega), limbsVal_cons, pow_step, mul_comm (2 ^ (64 * k)),
        ← Nat.div_div_eq_div_mul]
      congr 2
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx, Nat.zero_add]

/-- Bit $i$ of the value. -/
@[step] theorem bit_n_spec {N : Usize} (a : Std.Array U64 N) (i : Usize) (hi : i.val < 64 * N.val) :
    limbs.bit_n a i ⦃ b => b.val = limbsVal a.val / 2 ^ i.val % 2 ⦄ := by
  unfold limbs.bit_n
  step as ⟨k, hk⟩
  step as ⟨x, hx⟩
  step as ⟨j, hj⟩
  step as ⟨y, hy⟩
  have hkN : k.val < a.val.length := by simp; scalar_tac
  have hj64 : j.val < 64 := by scalar_tac
  have hi' : i.val = 64 * k.val + j.val := by scalar_tac
  rw [UScalar.val_and, hy, Nat.shiftRight_eq_div_pow, hx, ← limbsVal_div_pow_mod _ _ hkN, hi',
    Nat.pow_add, ← Nat.div_div_eq_div_mul]
  generalize limbsVal a.val / 2 ^ (64 * k.val) = Y
  have h64 : (2 : Nat) ^ 64 = 2 ^ j.val * 2 ^ (64 - j.val) := by rw [← Nat.pow_add]; congr 1; omega
  rw [h64, Nat.mod_mul_right_div_self, show (1#u64).val = 1 from rfl, Nat.and_one_is_mod,
    Nat.mod_mod_of_dvd _ (Dvd.intro_left (2 ^ (64 - j.val - 1)) (by rw [← Nat.pow_succ]; congr 1; omega))]

theorem limbsVal_eq_zero (l : List U64) : limbsVal l = 0 ↔ ∀ k (h : k < l.length), l[k].val = 0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [limbsVal_cons]
    constructor
    · intro h k hk
      cases k with
      | zero => simp; omega
      | succ k => simp only [List.getElem_cons_succ]; exact (ih.mp (by omega)) k (by simp at hk; omega)
    · intro h
      have h0 := h 0 (by simp)
      have hl : limbsVal l = 0 := ih.mpr (fun k hk => h (k + 1) (by simp; omega))
      simp at h0; simp [h0, hl]

theorem is_zero_n_loop_spec {N : Usize} (a : Std.Array U64 N) (i : Usize) (hi : i.val ≤ N.val)
    (hz : ∀ k (h : k < a.val.length), k < i.val → a.val[k].val = 0) :
    limbs.is_zero_n_loop a i ⦃ b => b = decide (limbsVal a.val = 0) ⦄ := by
  unfold limbs.is_zero_n_loop
  split
  · step as ⟨x, hx⟩
    have hil : i.val < a.val.length := by simp; scalar_tac
    split
    · simp only [WP.spec_ok]
      have : x.val ≠ 0 := by
        intro h
        have hx0 : x = 0#u64 := UScalar.eq_of_val_eq (by simpa using h)
        rename_i hne; simp [hx0] at hne
      have hne : limbsVal a.val ≠ 0 := fun h => this (by rw [hx]; exact (limbsVal_eq_zero _).mp h _ hil)
      simp [hne]
    · step as ⟨i1, hi1⟩
      apply is_zero_n_loop_spec a i1 (by scalar_tac)
      intro k hk hki
      by_cases hk' : k < i.val
      · exact hz k hk hk'
      · have : k = i.val := by scalar_tac
        subst this
        rename_i hne
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
        rw [← hx, hne]; rfl
  · have hN : i.val = N.val := by scalar_tac
    simp only [WP.spec_ok]
    have : limbsVal a.val = 0 := (limbsVal_eq_zero _).mpr (fun k hk => hz k hk (by simp at hk; omega))
    simp [this]
termination_by N.val - i.val
decreasing_by scalar_decr_tac

/-- The value is 0. -/
@[step] theorem is_zero_n_spec {N : Usize} (a : Std.Array U64 N) :
    limbs.is_zero_n a ⦃ b => b = decide (limbsVal a.val = 0) ⦄ := by
  unfold limbs.is_zero_n
  exact is_zero_n_loop_spec a 0#usize (by simp) (fun k _ h => absurd h (by simp))

theorem log2_n_loop_spec {N : Usize} (a : Std.Array U64 N) (i : Usize) (hi : i.val ≤ 64 * N.val)
    (hlt : limbsVal a.val < 2 ^ i.val) :
    limbs.log2_n_loop a i ⦃ r => r.val = Nat.log2 (limbsVal a.val) ⦄ := by
  unfold limbs.log2_n_loop
  split
  · step as ⟨i1, hi1⟩
    step with bit_n_spec a i1 (by scalar_tac) as ⟨b, hb⟩
    have hpow : (2 : Nat) ^ i.val = 2 ^ i1.val * 2 := by rw [hi1, ← Nat.pow_succ]; congr 1; scalar_tac
    split
    · simp only [WP.spec_ok]
      rename_i h1
      have hb1 : limbsVal a.val / 2 ^ i1.val % 2 = 1 := by rw [← hb, h1]; rfl
      have hne : limbsVal a.val ≠ 0 := by intro h; rw [h] at hb1; simp at hb1
      apply le_antisymm
      · apply (Nat.le_log2 hne).mpr
        have := Nat.div_mul_le_self (limbsVal a.val) (2 ^ i1.val)
        have h2 : 1 ≤ limbsVal a.val / 2 ^ i1.val :=
          Nat.pos_of_ne_zero (fun h => by rw [h] at hb1; simp at hb1)
        calc 2 ^ i1.val ≤ limbsVal a.val / 2 ^ i1.val * 2 ^ i1.val := Nat.le_mul_of_pos_left _ h2
          _ ≤ _ := this
      · have := (Nat.log2_lt hne (k := i1.val + 1)).mpr (by rw [Nat.pow_succ, ← hpow]; exact hlt)
        omega
    · rename_i h1
      apply log2_n_loop_spec a i1 (by scalar_tac)
      have hb0 : limbsVal a.val / 2 ^ i1.val % 2 = 0 := by
        have hne : b.val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq (by simpa using h))
        rcases Nat.mod_two_eq_zero_or_one (limbsVal a.val / 2 ^ i1.val) with h | h
        · exact h
        · exact absurd (hb.trans h) hne
      have hq : limbsVal a.val / 2 ^ i1.val < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [hpow] at hlt; linarith
      have : limbsVal a.val / 2 ^ i1.val = 0 := by
        generalize limbsVal a.val / 2 ^ i1.val = X at hb0 hq; omega
      rwa [Nat.div_eq_zero_iff_lt (by positivity)] at this
  · have : i.val = 0 := by scalar_tac
    rw [this] at hlt
    have : limbsVal a.val = 0 := by omega
    simp [this]
termination_by i.val
decreasing_by scalar_decr_tac

/-- $\lfloor \log_2 a \rfloor$ (0 for 0), as Lean's `Nat.log2`. -/
@[step] theorem log2_n_spec {N : Usize} (a : Std.Array U64 N) (hN : 64 * N.val ≤ Usize.max) :
    limbs.log2_n a ⦃ r => r.val = Nat.log2 (limbsVal a.val) ⦄ := by
  unfold limbs.log2_n
  step as ⟨i, hi⟩
  apply log2_n_loop_spec a i (by scalar_tac)
  have := limbsVal_lt a.val
  simp at this; rw [hi]; exact this

/-! ## Long division -/

@[simp] theorem limbsVal_replicate_zero (n : Nat) : limbsVal (List.replicate n 0#u64) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, limbsVal_cons, ih]; rfl

theorem div_pow_pred (v i : Nat) (hi : 0 < i) :
    v / 2 ^ (i - 1) = 2 * (v / 2 ^ i) + v / 2 ^ (i - 1) % 2 := by
  have : v / 2 ^ i = v / 2 ^ (i - 1) / 2 := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]; congr 2; omega
  rw [this]; omega

/-- A carry that the true value leaves no room for is 0. -/
theorem carry_zero {lo co V M : Nat} (h : lo + M * co = V) (hV : V < M) : co = 0 ∧ lo = V := by
  have h1 : M * co < M * 1 := by omega
  have := Nat.lt_of_mul_lt_mul_left h1
  have hco : co = 0 := by omega
  subst hco; simpa using h

/-- One step of long division: the next prefix $2A + c$ against $b$, given $r = A \bmod b$. -/
theorem div_step (A b c : Nat) (hb : 0 < b) (hc : c ≤ 1) :
    (2 * (A % b) + c < b → (2 * A + c) / b = 2 * (A / b) ∧ (2 * A + c) % b = 2 * (A % b) + c) ∧
    (b ≤ 2 * (A % b) + c →
      (2 * A + c) / b = 2 * (A / b) + 1 ∧ (2 * A + c) % b = 2 * (A % b) + c - b) := by
  have hA := (Nat.div_add_mod A b).symm
  have hr := Nat.mod_lt A hb
  generalize A / b = Q at hA
  generalize A % b = R at hA hr
  subst hA
  have e : 2 * (b * Q + R) + c = (2 * R + c) + b * (2 * Q) := by ring
  rw [e]
  constructor
  · intro h
    rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
    simp
  · intro h
    have e2 : 2 * R + c + b * (2 * Q) = (2 * R + c - b) + b * (2 * Q + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    have hlt : 2 * R + c - b < b := by omega
    rw [e2, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hlt, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hlt]
    simp

theorem divmod_n_loop_spec {N : Usize} (a b q r : Std.Array U64 N) (i : Usize)
    (hi : i.val ≤ 64 * N.val) (hb0 : 0 < limbsVal b.val) (hb2 : 2 * limbsVal b.val ≤ 2 ^ (64 * N.val))
    (hq : limbsVal q.val = limbsVal a.val / 2 ^ i.val / limbsVal b.val)
    (hr : limbsVal r.val = limbsVal a.val / 2 ^ i.val % limbsVal b.val) :
    limbs.divmod_n_loop a b q r i ⦃ res =>
      limbsVal res.1.val = limbsVal a.val / limbsVal b.val ∧
      limbsVal res.2.val = limbsVal a.val % limbsVal b.val ⦄ := by
  unfold limbs.divmod_n_loop
  have haN : limbsVal a.val < 2 ^ (64 * N.val) := by have := limbsVal_lt a.val; simpa using this
  split
  · have hipos : 0 < i.val := by scalar_tac
    step as ⟨i1, hi1⟩
    step with bit_n_spec a i1 (by scalar_tac) as ⟨c, hc⟩
    have hc1 : c.val ≤ 1 := by rw [hc]; omega
    step with shl1_n_spec r c hc1 as ⟨r2, co, hr2, hco⟩
    have hA : limbsVal a.val / 2 ^ i1.val = 2 * (limbsVal a.val / 2 ^ i.val) + c.val := by
      rw [hc, hi1]; exact div_pow_pred _ _ (by scalar_tac)
    have hA'lt : limbsVal a.val / 2 ^ i1.val < 2 ^ (64 * N.val) :=
      lt_of_le_of_lt (Nat.div_le_self _ _) haN
    have hstep := div_step (limbsVal a.val / 2 ^ i.val) (limbsVal b.val) c.val hb0 hc1
    rw [← hA] at hstep
    rw [← hr] at hstep
    have hrb : limbsVal r.val < limbsVal b.val := by rw [hr]; exact Nat.mod_lt _ hb0
    obtain ⟨-, hr2v⟩ := carry_zero hr2 (by omega)
    rw [← hr2v] at hstep
    step as ⟨lt, hlt⟩
    split
    · rename_i hl
      have hl' : limbsVal r2.val < limbsVal b.val := by simpa [hl] using hlt.symm
      obtain ⟨hdiv, hmod⟩ := hstep.1 hl'
      step with shl1_n_spec q 0#u64 (by simp) as ⟨q1, cq, hq1, _hcq⟩
      rw [hq, Nat.add_zero, ← hdiv] at hq1
      have hq1v := (carry_zero hq1 (lt_of_le_of_lt (Nat.div_le_self _ _) hA'lt)).2
      have hi1' : i1.val ≤ 64 * N.val := by rw [hi1]; omega
      have hdec : i1.val < i.val := by omega
      clear hstep hA hr2 hlt
      exact divmod_n_loop_spec a b q1 r2 i1 hi1' hb0 hb2 hq1v hmod.symm
    · rename_i hl
      have hl' : limbsVal b.val ≤ limbsVal r2.val := by
        have : ¬ limbsVal r2.val < limbsVal b.val := by simpa [hl] using hlt.symm
        omega
      obtain ⟨hdiv, hmod⟩ := hstep.2 hl'
      step with sub_n_spec r2 b as ⟨d, w, hd, _hw⟩
      have hdv : limbsVal d.val = limbsVal r2.val - limbsVal b.val := by
        have := (carry_zero (lo := limbsVal r2.val - limbsVal b.val) (M := 2 ^ (64 * N.val))
          (co := w.val) (V := limbsVal d.val) (by omega) (by have := limbsVal_lt d.val; simpa using this))
        omega
      step with shl1_n_spec q 1#u64 (by simp) as ⟨q1, cq, hq1, _hcq⟩
      rw [hq, ← hdiv] at hq1
      have hq1v := (carry_zero hq1 (lt_of_le_of_lt (Nat.div_le_self _ _) hA'lt)).2
      have hi1' : i1.val ≤ 64 * N.val := by rw [hi1]; omega
      have hdec : i1.val < i.val := by omega
      have hdm : limbsVal d.val = limbsVal a.val / 2 ^ i1.val % limbsVal b.val := by rw [hdv, hmod]
      clear hstep hA hr2 hlt hd
      exact divmod_n_loop_spec a b q1 d i1 hi1' hb0 hb2 hq1v hdm
  · have : i.val = 0 := by scalar_tac
    simp only [WP.spec_ok]
    rw [this] at hq hr
    simpa using And.intro hq hr
termination_by i.val
decreasing_by all_goals assumption

/-- Long division: $\lfloor a/b \rfloor$ and $a \bmod b$, for $0 < b$ and $2b \le 2^{64N}$. -/
@[step] theorem divmod_n_spec {N : Usize} (a b : Std.Array U64 N) (hN : 64 * N.val ≤ Usize.max)
    (hb0 : 0 < limbsVal b.val) (hb2 : 2 * limbsVal b.val ≤ 2 ^ (64 * N.val)) :
    limbs.divmod_n a b ⦃ res =>
      limbsVal res.1.val = limbsVal a.val / limbsVal b.val ∧
      limbsVal res.2.val = limbsVal a.val % limbsVal b.val ⦄ := by
  unfold limbs.divmod_n
  step as ⟨i, hi⟩
  have haN : limbsVal a.val < 2 ^ (64 * N.val) := by have := limbsVal_lt a.val; simpa using this
  have h0 : limbsVal a.val / 2 ^ i.val = 0 := by rw [hi]; exact Nat.div_eq_of_lt haN
  apply divmod_n_loop_spec a b _ _ i (by scalar_tac) hb0 hb2
  · rw [h0]; simp [Std.Array.repeat_val]
  · rw [h0]; simp [Std.Array.repeat_val]

end Refines.JamCryptoField
