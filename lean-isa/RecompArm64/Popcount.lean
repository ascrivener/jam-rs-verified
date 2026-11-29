import RecompArm64.Insts
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The SWAR population count (`countSetBits32/64`)

`swar_toNat`: the four SWAR stages (`s1`…`s4`, the values the template computes in X13) give the
sum, over the eight bytes of `x`, of the per-byte count `w`. The proof writes each stage as eight
base-256 digits (`H8`): masks act digitwise (`and_H8`), shifts move one carry bit between digits
(`shr*_H8`), and the per-digit facts are checked by `decide +kernel` over the 256 byte values.
-/

namespace Recomp.Arm64.Pop

/-- `(a + 256·B) &&& (c + 256·D) = (a &&& c) + 256·(B &&& D)` for bytes `a`, `c`. -/
theorem and_byte (a B c D : Nat) (ha : a < 256) (hc : c < 256) :
    (a + 256 * B) &&& (c + 256 * D) = (a &&& c) + 256 * (B &&& D) := by
  apply Nat.eq_of_testBit_eq; intro i
  have h256 : (256 : Nat) = 2 ^ 8 := rfl
  have hac : a &&& c < 2 ^ 8 := Nat.and_lt_two_pow _ (by omega)
  rw [h256, Nat.testBit_and]
  rw [Nat.add_comm a, Nat.add_comm c, Nat.add_comm (a &&& c)]
  rw [Nat.testBit_two_pow_mul_add _ (by omega), Nat.testBit_two_pow_mul_add _ (by omega),
    Nat.testBit_two_pow_mul_add _ hac]
  split <;> simp [Nat.testBit_and]

end Recomp.Arm64.Pop

namespace Recomp.Arm64.Pop

/-- Eight base-256 digits, Horner form. -/
def H8 (a : Nat → Nat) : Nat :=
  a 0 + 256 * (a 1 + 256 * (a 2 + 256 * (a 3 + 256 * (a 4 + 256 * (a 5 + 256 * (a 6 + 256 * a 7))))))

theorem and_H8 (a c : Nat → Nat) (ha : ∀ m, a m < 256) (hc : ∀ m, c m < 256) :
    H8 a &&& H8 c = H8 (fun m => a m &&& c m) := by
  unfold H8
  rw [and_byte _ _ _ _ (ha 0) (hc 0), and_byte _ _ _ _ (ha 1) (hc 1), and_byte _ _ _ _ (ha 2) (hc 2),
    and_byte _ _ _ _ (ha 3) (hc 3), and_byte _ _ _ _ (ha 4) (hc 4), and_byte _ _ _ _ (ha 5) (hc 5),
    and_byte _ _ _ _ (ha 6) (hc 6)]

theorem H8_lt (a : Nat → Nat) (ha : ∀ m, a m < 256) : H8 a < 2 ^ 64 := by
  have := ha 0; have := ha 1; have := ha 2; have := ha 3; have := ha 4; have := ha 5; have := ha 6
  have := ha 7
  unfold H8; omega

/-- The digits of `x`. -/
def dig (x : Nat) (m : Nat) : Nat := if m < 8 then x / 2 ^ (8 * m) % 256 else 0

theorem dig_lt (x m : Nat) : dig x m < 256 := by
  unfold dig; split
  · exact Nat.mod_lt _ (by decide)
  · decide

theorem H8_dig (x : Nat) (hx : x < 2 ^ 64) : H8 (dig x) = x := by
  simp only [H8, dig]; norm_num; omega

theorem H8_congr (a b : Nat → Nat) (h : ∀ m, m < 8 → a m = b m) : H8 a = H8 b := by
  unfold H8
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide), h 7 (by decide)]

/-- Facts about digits `0..7`, for `omega`. -/
macro "digs" a:term : tactic => `(tactic| (
  have := $a 0; have := $a 1; have := $a 2; have := $a 3; have := $a 4; have := $a 5;
  have := $a 6; have := $a 7))

theorem shr1_H8 (a : Nat → Nat) (ha : ∀ m, a m < 256) (h8 : a 8 = 0) :
    H8 a / 2 = H8 (fun m => a m / 2 + 128 * (a (m + 1) % 2)) := by
  digs ha; simp only [H8, Nat.reduceAdd, h8]; omega

theorem shr2_H8 (a : Nat → Nat) (ha : ∀ m, a m < 256) (h8 : a 8 = 0) :
    H8 a / 4 = H8 (fun m => a m / 4 + 64 * (a (m + 1) % 4)) := by
  digs ha; simp only [H8, Nat.reduceAdd, h8]; omega

theorem shr4_H8 (a : Nat → Nat) (ha : ∀ m, a m < 256) (h8 : a 8 = 0) :
    H8 a / 16 = H8 (fun m => a m / 16 + 16 * (a (m + 1) % 16)) := by
  digs ha; simp only [H8, Nat.reduceAdd, h8]; omega

theorem const_H8 (c : Nat) : H8 (fun _ => c) = c * 0x0101010101010101 := by
  simp only [H8]; omega

/-! Per-digit stages. -/
def f1 (d : Nat) : Nat := d - (d / 2 &&& 0x55)
def f2 (e : Nat) : Nat := (e &&& 0x33) + (e / 4 &&& 0x33)
def f3 (e : Nat) : Nat := (e + e / 16) % 16
def w (d : Nat) : Nat := f3 (f2 (f1 d))

theorem p1 : ∀ d, d < 256 → ∀ b, b < 2 → (d / 2 + 128 * b) &&& 0x55 = d / 2 &&& 0x55 := by decide +kernel
theorem p1le : ∀ d, d < 256 → d / 2 &&& 0x55 ≤ d := by decide +kernel
theorem p2 : ∀ d, d < 256 → ∀ b, b < 4 → (f1 d / 4 + 64 * b) &&& 0x33 = f1 d / 4 &&& 0x33 := by decide +kernel
theorem f1lt : ∀ d, d < 256 → f1 d < 256 := by decide +kernel
theorem f2le : ∀ d, d < 256 → f2 (f1 d) ≤ 68 ∧ f2 (f1 d) % 16 ≤ 4 := by decide +kernel
theorem wle : ∀ d, d < 256 → w d ≤ 8 := by decide +kernel
theorem and33 : ∀ d, d < 256 → f1 d &&& 0x33 < 256 := by decide +kernel

def M1 : BitVec 64 := 0x5555555555555555#64
def M2 : BitVec 64 := 0x3333333333333333#64
def M4 : BitVec 64 := 0x0f0f0f0f0f0f0f0f#64
def K : BitVec 64 := 0x0101010101010101#64

def s1 (x : BitVec 64) : BitVec 64 := x - ((x >>> 1) &&& M1)
def s2 (v : BitVec 64) : BitVec 64 := (v &&& M2) + ((v >>> 2) &&& M2)
def s3 (v : BitVec 64) : BitVec 64 := (v + (v >>> 4)) &&& M4
def s4 (v : BitVec 64) : BitVec 64 := (v * K) >>> 56

theorem toNat_c (c : Nat) (hc : c < 256) :
    (BitVec.ofNat 64 (c * 0x0101010101010101)).toNat = H8 (fun _ => c) := by
  rw [const_H8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem s1_toNat (x : BitVec 64) : (s1 x).toNat = H8 (fun m => f1 (dig x.toNat m)) := by
  have ha := dig_lt x.toNat
  have h8 : dig x.toNat 8 = 0 := rfl
  have hx := H8_dig x.toNat x.isLt
  generalize dig x.toNat = a at ha h8 hx ⊢
  have hy : ((x >>> 1) &&& M1).toNat = H8 (fun m => a m / 2 &&& 0x55) := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show M1.toNat = H8 (fun _ => 0x55) from (toNat_c 0x55 (by decide)) ▸ rfl, ← hx,
      shr1_H8 _ ha h8, and_H8 _ _ (fun m => by have := ha m; have := ha (m + 1); omega) (fun _ => by decide)]
    exact H8_congr _ _ fun m _ => p1 _ (ha m) _ (Nat.mod_lt _ (by decide))
  unfold s1
  rw [BitVec.toNat_sub, hy, ← hx]
  have hle := fun m => p1le _ (ha m)
  digs ha; digs hle
  simp only [H8, f1]
  omega

theorem H8_add (a b : Nat → Nat) : H8 a + H8 b = H8 (fun m => a m + b m) := by
  simp only [H8]; omega

theorem f1_zero : f1 0 = 0 := by decide
theorem f2_zero : f2 0 = 0 := by decide

theorem s2_toNat (v : BitVec 64) (e : Nat → Nat) (he : ∀ m, e m < 256) (h8 : e 8 = 0)
    (hv : v.toNat = H8 (fun m => f1 (e m))) : (s2 v).toNat = H8 (fun m => f2 (f1 (e m))) := by
  have hb : ∀ m, f1 (e m) < 256 := fun m => f1lt _ (he m)
  have hb8 : f1 (e 8) = 0 := by rw [h8, f1_zero]
  have hA : (v &&& M2).toNat = H8 (fun m => f1 (e m) &&& 0x33) := by
    rw [BitVec.toNat_and, show M2.toNat = H8 (fun _ => 0x33) from (toNat_c 0x33 (by decide)) ▸ rfl, hv,
      and_H8 _ _ hb (fun _ => by decide)]
  have hB : ((v >>> 2) &&& M2).toNat = H8 (fun m => f1 (e m) / 4 &&& 0x33) := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show M2.toNat = H8 (fun _ => 0x33) from (toNat_c 0x33 (by decide)) ▸ rfl, hv,
      shr2_H8 (fun m => f1 (e m)) hb hb8,
      and_H8 _ _ (fun m => by have := hb m; have := hb (m + 1); omega) (fun _ => by decide)]
    exact H8_congr _ _ fun m _ => p2 _ (he m) _ (Nat.mod_lt _ (by decide))
  unfold s2
  rw [BitVec.toNat_add, hA, hB, H8_add, Nat.mod_eq_of_lt (H8_lt _ fun m => by
    have := f2le _ (he m); simp only [f2] at this; omega)]
  rfl

theorem s3_toNat (v : BitVec 64) (e : Nat → Nat) (he : ∀ m, e m < 256) (h8 : e 8 = 0)
    (hv : v.toNat = H8 (fun m => f2 (f1 (e m)))) : (s3 v).toNat = H8 (fun m => w (e m)) := by
  have hf := fun m => f2le _ (he m)
  have hb : ∀ m, f2 (f1 (e m)) < 256 := fun m => by have := hf m; omega
  have hb8 : f2 (f1 (e 8)) = 0 := by rw [h8, f1_zero, f2_zero]
  have hS : (v >>> 4).toNat = H8 (fun m => f2 (f1 (e m)) / 16 + 16 * (f2 (f1 (e (m + 1))) % 16)) := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hv, shr4_H8 (fun m => f2 (f1 (e m))) hb hb8]
  have hP : (v + (v >>> 4)).toNat =
      H8 (fun m => f2 (f1 (e m)) + (f2 (f1 (e m)) / 16 + 16 * (f2 (f1 (e (m + 1))) % 16))) := by
    rw [BitVec.toNat_add, hS, hv, H8_add, Nat.mod_eq_of_lt (H8_lt _ fun m => by
      have := hf m; have := hf (m + 1); omega)]
  unfold s3
  rw [BitVec.toNat_and, hP, show M4.toNat = H8 (fun _ => 0x0f) from (toNat_c 0x0f (by decide)) ▸ rfl,
    and_H8 _ _ (fun m => by have := hf m; have := hf (m + 1); omega) (fun _ => by decide)]
  refine H8_congr _ _ fun m _ => ?_
  rw [show (0x0f : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [w, f3]
  omega

theorem s4_toNat (v : BitVec 64) (e : Nat → Nat) (he : ∀ m, e m < 256)
    (hv : v.toNat = H8 (fun m => w (e m))) :
    (s4 v).toNat = w (e 0) + w (e 1) + w (e 2) + w (e 3) + w (e 4) + w (e 5) + w (e 6) + w (e 7) := by
  have hw := fun m => wle _ (he m)
  unfold s4
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_mul, hv,
    show K.toNat = 0x0101010101010101 from rfl]
  have ex : H8 (fun m => w (e m)) * 0x0101010101010101 =
      (((w (e 0)) * 256 ^ 0 + (w (e 0) + w (e 1)) * 256 ^ 1 + (w (e 0) + w (e 1) + w (e 2)) * 256 ^ 2 + (w (e 0) + w (e 1) + w (e 2) + w (e 3)) * 256 ^ 3 + (w (e 0) + w (e 1) + w (e 2) + w (e 3) + w (e 4)) * 256 ^ 4 + (w (e 0) + w (e 1) + w (e 2) + w (e 3) + w (e 4) + w (e 5)) * 256 ^ 5 + (w (e 0) + w (e 1) + w (e 2) + w (e 3) + w (e 4) + w (e 5) + w (e 6)) * 256 ^ 6) + 2 ^ 56 * (w (e 0) + w (e 1) + w (e 2) + w (e 3) + w (e 4) + w (e 5) + w (e 6) + w (e 7))) + 2 ^ 64 * (w (e 1) * 256 ^ 0 + w (e 2) * 256 ^ 0 + w (e 2) * 256 ^ 1 + w (e 3) * 256 ^ 0 + w (e 3) * 256 ^ 1 + w (e 3) * 256 ^ 2 + w (e 4) * 256 ^ 0 + w (e 4) * 256 ^ 1 + w (e 4) * 256 ^ 2 + w (e 4) * 256 ^ 3 + w (e 5) * 256 ^ 0 + w (e 5) * 256 ^ 1 + w (e 5) * 256 ^ 2 + w (e 5) * 256 ^ 3 + w (e 5) * 256 ^ 4 + w (e 6) * 256 ^ 0 + w (e 6) * 256 ^ 1 + w (e 6) * 256 ^ 2 + w (e 6) * 256 ^ 3 + w (e 6) * 256 ^ 4 + w (e 6) * 256 ^ 5 + w (e 7) * 256 ^ 0 + w (e 7) * 256 ^ 1 + w (e 7) * 256 ^ 2 + w (e 7) * 256 ^ 3 + w (e 7) * 256 ^ 4 + w (e 7) * 256 ^ 5 + w (e 7) * 256 ^ 6) := by
    simp only [H8]; ring
  digs hw
  have hL : (w (e 0)) * 256 ^ 0 + (w (e 0) + w (e 1)) * 256 ^ 1 + (w (e 0) + w (e 1) + w (e 2)) * 256 ^ 2 + (w (e 0) + w (e 1) + w (e 2) + w (e 3)) * 256 ^ 3 + (w (e 0) + w (e 1) + w (e 2) + w (e 3) + w (e 4)) * 256 ^ 4 + (w (e 0) + w (e 1) + w (e 2) + w (e 3) + w (e 4) + w (e 5)) * 256 ^ 5 + (w (e 0) + w (e 1) + w (e 2) + w (e 3) + w (e 4) + w (e 5) + w (e 6)) * 256 ^ 6 < 2 ^ 56 := by norm_num; linarith
  have hlt : ((w (e 0)) * 256 ^ 0 + (w (e 0) + w (e 1)) * 256 ^ 1 + (w (e 0) + w (e 1) + w (e 2)) * 256 ^ 2 + (w (e 0) + w (e 1) + w (e 2) + w (e 3)) * 256 ^ 3 + (w (e 0) + w (e 1) + w (e 2) + w (e 3) + w (e 4)) * 256 ^ 4 + (w (e 0) + w (e 1) + w (e 2) + w (e 3) + w (e 4) + w (e 5)) * 256 ^ 5 + (w (e 0) + w (e 1) + w (e 2) + w (e 3) + w (e 4) + w (e 5) + w (e 6)) * 256 ^ 6) + 2 ^ 56 * (w (e 0) + w (e 1) + w (e 2) + w (e 3) + w (e 4) + w (e 5) + w (e 6) + w (e 7)) < 2 ^ 64 := by norm_num; linarith
  rw [ex, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt hL, Nat.zero_add]

/-- **The SWAR popcount**: the four stages compute the sum of the per-byte counts `w`. -/
theorem swar_toNat (x : BitVec 64) :
    (s4 (s3 (s2 (s1 x)))).toNat = w (dig x.toNat 0) + w (dig x.toNat 1) + w (dig x.toNat 2) +
      w (dig x.toNat 3) + w (dig x.toNat 4) + w (dig x.toNat 5) + w (dig x.toNat 6) +
      w (dig x.toNat 7) :=
  s4_toNat _ _ (dig_lt _) (s3_toNat _ _ (dig_lt _) rfl (s2_toNat _ _ (dig_lt _) rfl (s1_toNat x)))

end Recomp.Arm64.Pop
