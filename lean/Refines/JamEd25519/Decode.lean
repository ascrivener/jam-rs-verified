import Refines.JamEd25519.Edwards
import Bridge.Bytes

/-! # Point decoding under ZIP 215 (`crates/jam-ed25519/src/decode.rs`)

`decode_at_spec`: the 32 octets at `off` decode as jam-lean's `Ed25519.decode zip215` (via the
restatement `Spec.Ed25519.decode_eq`), `none` included. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamEd25519

open jam_ed25519 Refines.JamCryptoField Bridge
open JamCrypto (Point)
open JamCrypto.Ed25519 (curve)

local notation "pp" => JamCrypto.Ed25519.p

/-- A Rust optional point and a jam-lean optional point agree. -/
def OptPt (o : Option edwards.Point) (v : Option Point) : Prop :=
  match o, v with
  | none, none => True
  | some P, some p => PtRepr P p
  | _, _ => False

theorem leToNat_map (l : List U8) : JamCrypto.Modular.leToNat (l.map fun b => UInt8.ofNat b.val) = leU8 l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, Spec.Ed25519.leToNat_cons, ih, leU8]
    congr 1
    rw [UInt8.toNat_ofNat_of_lt' (show b.val < 256 by scalar_tac)]

theorem sbytes_window (bs : Slice U8) (off : Nat) :
    ((sbytes bs).drop off).take 32 = ((bs.val.drop off).take 32).map fun b => UInt8.ofNat b.val := by
  simp [sbytes, List.map_drop, List.map_take]

theorem if_pos' {c : Prop} [Decidable c] (h : c) {α : Sort _} {t e : α} : (if c then t else e) = t := by
  simp [h]

theorem if_neg' {c : Prop} [Decidable c] (h : ¬c) {α : Sort _} {t e : α} : (if c then t else e) = e := by
  simp [h]

theorem leU8_lt (l : List U8) : leU8 l < 256 ^ l.length := by
  induction l with
  | nil => simp [leU8]
  | cons b l ih =>
    simp only [leU8, List.length_cons, pow_succ]
    have : b.val < 256 := by scalar_tac
    nlinarith

/-- Splitting the top bit off four limbs: clearing it leaves $N \bmod 2^{255}$, and the bit is
    $\lfloor N / 2^{255} \rfloor$. -/
theorem top_split (n : Std.Array U64 4#usize) (i1 : U64)
    (hi1 : i1.val = (n.val[3]!).val % 9223372036854775808) :
    limbsVal (n.set 3#usize i1).val = limbsVal n.val % 2 ^ 255 ∧
    (n.val[3]!).val / 2 ^ 63 = limbsVal n.val / 2 ^ 255 := by
  simp only [Std.Array.set_val_eq]
  have hl : n.val.length = 4 := by simp
  generalize n.val = l at hi1 hl ⊢
  match l, hl with
  | [a, b, c, d], _ =>
    simp only [List.getElem!_cons_succ, List.getElem!_cons_zero] at hi1 ⊢
    simp only [show ((3#usize : Usize).val) = 3 from rfl, List.set_cons_succ, List.set_cons_zero,
      limbsVal_cons, limbsVal_nil]
    have ha : a.val < 2 ^ 64 := by scalar_tac
    have hb : b.val < 2 ^ 64 := by scalar_tac
    have hc : c.val < 2 ^ 64 := by scalar_tac
    have hd : d.val < 2 ^ 64 := by scalar_tac
    constructor <;> omega

@[step] theorem decode_at_spec (bs : Slice U8) (off : Usize) (hb : off.val + 32 ≤ bs.length) :
    decode.decode_at bs off ⦃ o =>
      OptPt o (JamCrypto.Ed25519.decode JamCrypto.Ed25519.zip215 (((sbytes bs).drop off.val).take 32)) ⦄ := by
  unfold decode.decode_at
  step with limbs_from_le_spec 4#usize bs off (by simpa using hb) as ⟨n, hn⟩
  step as ⟨i, hi⟩
  step as ⟨sign, hsign⟩
  step as ⟨i1, hi1⟩
  step as ⟨n1, hn1⟩
  step as ⟨b, hb⟩
  have hp : limbsVal field.FE.p.val = pp := fe_ok.hp
  generalize hL : (bs.val.drop off.val).take 32 = L at hn
  have hN : limbsVal n.val = leU8 L := by simpa using hn
  obtain ⟨hlo, hsg⟩ := top_split n i1 (by rw [hi1, hi]; simp)
  rw [← hn1, hN] at hlo
  rw [hN] at hsg
  generalize hNn : leU8 L = N at hlo hsg
  have hsign' : sign.val = N / 2 ^ 255 := by
    rw [hsign, Nat.shiftRight_eq_div_pow, ← hsg, hi]; simp
  have hp255 : pp < 2 ^ 255 := by rw [Spec.Ed25519.p_eq]; norm_num
  have hp2 : 2 ^ 255 < 2 * pp := by rw [Spec.Ed25519.p_eq]; norm_num
  have hyi : (if b = true then ok n1 else do
      let (r, _) ← jam_crypto_field.limbs.sub_n n1 field.FE.p
      ok r) ⦃ yi => limbsVal yi.val = N % 2 ^ 255 % pp ⦄ := by
    split
    · rename_i hb1
      rw [hb, hp, hlo] at hb1
      simp only [decide_eq_true_eq] at hb1
      simp only [WP.spec_ok]; rw [hlo, Nat.mod_eq_of_lt hb1]
    · rename_i hb1
      rw [hb, hp, hlo] at hb1
      simp only [decide_eq_true_eq, not_lt] at hb1
      step as ⟨r, w, hr2, hw⟩
      rw [hp, hlo] at hr2
      have h256 : (2:Nat) ^ (64 * 4) = 2 ^ 256 := rfl
      rw [h256] at hr2
      have hN255 : N % 2 ^ 255 < 2 ^ 255 := Nat.mod_lt _ (by norm_num)
      have hlt : limbsVal r.val < 2 ^ 256 := by have := limbsVal_lt r.val; simpa using this
      have hr : limbsVal r.val = N % 2 ^ 255 - pp := by
        generalize limbsVal r.val = R at hlt hr2 ⊢
        generalize w.val = W at hw hr2
        generalize N % 2 ^ 255 = M at hN255 hb1 hr2 ⊢
        omega
      rw [hr, Nat.mod_eq_sub_mod hb1, Nat.mod_eq_of_lt (a := N % 2 ^ 255 - pp) (by omega)]
  apply Aeneas.Std.WP.spec_bind hyi
  intro yi hyiv
  step with fe_from_int_spec yi (by rw [hyiv]; exact Nat.mod_lt _ p_pos) as ⟨y, hy⟩
  rw [hyiv] at hy
  rw [sbytes_window, hL, Spec.Ed25519.decode_eq, leToNat_map]
  have hLlen : L.length = 32 := by rw [← hL]; simp; scalar_tac
  have hlen32 : ((L.map fun b => UInt8.ofNat b.val).length == 32) = true := by simp [hLlen]
  rw [if_pos' hlen32, Option.bind_some, hNn]
  dsimp only
  generalize hY : N % 2 ^ 255 % pp = Y at hy ⊢
  step with fe_sq_spec hy as ⟨y2, hy2⟩
  step with fe_sub_spec hy2 fe_one_repr as ⟨u, hu⟩
  step with fe_mul_spec D_repr hy2 as ⟨f, hf⟩
  step with fe_add_spec hf fe_one_repr as ⟨v, hv⟩
  step with fe_inv_spec hv as ⟨f1, hf1⟩
  step with fe_mul_spec hu hf1 as ⟨w, hw⟩
  step with fe_pow_spec hw field.P_PLUS_3_DIV_8 as ⟨x0, hx0⟩
  step with fe_sq_spec hx0 as ⟨x0sq, hx0sq⟩
  step with fe_eq_spec hx0sq hw as ⟨b1, hb1⟩
  have hd : curve.d = JamCrypto.Ed25519.d := rfl
  have h38 : limbsVal field.P_PLUS_3_DIV_8.val = (pp + 3) / 8 := by
    rw [Spec.Ed25519.p_eq]; unfold field.P_PLUS_3_DIV_8; simp [limbsVal, Std.Array.make]
  rw [← hd]
  rw [Nat.mod_add_mod] at hv hf1 hw hx0 hx0sq hb1
  rw [h38] at hx0 hx0sq hb1
  generalize hW : JamCrypto.Modular.subMod (Y * Y % pp) 1 pp *
    JamCrypto.Modular.invMod ((curve.d * (Y * Y % pp) + 1) % pp) pp % pp = W at hw hx0 hx0sq hb1 ⊢
  generalize hX0 : JamCrypto.Modular.powMod W ((pp + 3) / 8) pp = X0 at hx0 hx0sq hb1 ⊢
  have hN256 : N < 2 ^ 256 := by
    rw [← hNn]; have := leU8_lt L; rw [hLlen] at this; simpa using this
  have hsgn : sign.val ≤ 1 := by rw [hsign']; omega
  -- the shared tail: the sign fix-up and the affine point
  have htail : ∀ (x : field.Fe) (X : Nat), FeRepr x X →
      (do
        let b2 ← field.is_odd x
        let odd ← if b2 = true then ok 1#u64 else ok 0#u64
        let x1 ← if (odd != sign) = true then field.neg x else ok x
        let p ← edwards.of_affine x1 y
        ok (some p)) ⦃ o =>
        OptPt o (some (curve.ofAffine
          (if (X % 2 != N / 2 ^ 255) = true then JamCrypto.Modular.subMod 0 X pp else X) Y)) ⦄ := by
    intro x X hx
    step with fe_is_odd_spec hx as ⟨b2, hb2⟩
    have hodd : ∀ odd : U64, odd.val = X % 2 →
        ((odd != sign) = true ↔ (X % 2 != N / 2 ^ 255) = true) := by
      intro odd ho
      simp only [bne_iff_ne, ne_eq]
      constructor
      · intro h1 h2; apply h1; apply UScalar.eq_of_val_eq; rw [ho, h2, hsign']
      · intro h1 h2; apply h1; rw [← ho, h2, hsign']
    have hcase : ∀ odd : U64, odd.val = X % 2 →
        (do
          let x1 ← if (odd != sign) = true then field.neg x else ok x
          let p ← edwards.of_affine x1 y
          ok (some p)) ⦃ o =>
          OptPt o (some (curve.ofAffine
            (if (X % 2 != N / 2 ^ 255) = true then JamCrypto.Modular.subMod 0 X pp else X) Y)) ⦄ := by
      intro odd ho
      by_cases hc : (X % 2 != N / 2 ^ 255) = true
      · rw [if_pos' ((hodd odd ho).mpr hc), if_pos' hc]
        step with fe_neg_spec hx as ⟨nx, hnx⟩
        step with of_affine_spec hnx hy as ⟨P, hP⟩
        exact hP
      · rw [if_neg' (fun h => hc ((hodd odd ho).mp h)), if_neg' hc]
        step with of_affine_spec hx hy as ⟨P, hP⟩
        exact hP
    by_cases h2 : b2 = true
    · simp only [h2, ↓reduceIte]
      apply Aeneas.Std.WP.spec_bind (Pₘ := fun o => o = 1#u64) (by simp)
      rintro _ rfl
      apply hcase; rw [hb2] at h2; simp at h2; rw [show ((1#u64 : U64).val) = 1 from rfl]; omega
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      apply Aeneas.Std.WP.spec_bind (Pₘ := fun o => o = 0#u64) (by simp)
      rintro _ rfl
      apply hcase; rw [hb2] at h2; simp at h2; rw [show ((0#u64 : U64).val) = 0 from rfl]; omega
  by_cases hc1 : X0 * X0 % pp = W
  · have : b1 = true := by rw [hb1]; simpa using hc1
    rw [if_pos' this, if_pos' (by simpa using hc1), Option.bind_some]
    exact htail x0 X0 hx0
  · have : b1 = false := by rw [hb1]; simpa using hc1
    rw [if_neg' (by simp [this]), if_neg' (by simpa using hc1)]
    step with fe_neg_spec hw as ⟨f2, hf2⟩
    step with fe_eq_spec hx0sq hf2 as ⟨b2, hb2⟩
    by_cases hc2 : X0 * X0 % pp = JamCrypto.Modular.subMod 0 W pp
    · have : b2 = true := by rw [hb2]; simpa using hc2
      rw [if_pos' this, if_pos' (by simpa using hc2), Option.bind_some]
      step with fe_mul_spec hx0 sqrtM1_repr as ⟨x, hx⟩
      exact htail x _ hx
    · have : b2 = false := by rw [hb2]; simpa using hc2
      rw [if_neg' (by simp [this]), if_neg' (by simpa using hc2)]
      simp [OptPt]

end Refines.JamEd25519
