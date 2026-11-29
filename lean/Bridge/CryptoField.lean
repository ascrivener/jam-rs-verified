import Aeneas

/-! # Limb arrays ↔ natural numbers

`limbsVal` reads a list of 64-bit limbs, least significant first, as the natural number
$\sum_i l_i \cdot 2^{64 i}$. It is the only bridge of the field crate (`crates/jam-crypto-field`):
a positional sum, with nothing reduced or clamped. Montgomery form is not hidden in it: the
theorems state the Montgomery relation explicitly (`Refines.JamCryptoField.Repr`).

`limbsVal_injective`: two limb lists of the same length (in particular two `[u64; N]` arrays)
with the same value are equal. -/

open Aeneas Aeneas.Std

namespace Bridge

/-- $\sum_i l_i \cdot 2^{64 i}$. -/
def limbsVal : List U64 → Nat
  | [] => 0
  | x :: l => x.val + 2 ^ 64 * limbsVal l

@[simp] theorem limbsVal_nil : limbsVal [] = 0 := rfl
@[simp] theorem limbsVal_cons (x : U64) (l : List U64) :
    limbsVal (x :: l) = x.val + 2 ^ 64 * limbsVal l := rfl

theorem limbsVal_append (l1 l2 : List U64) :
    limbsVal (l1 ++ l2) = limbsVal l1 + 2 ^ (64 * l1.length) * limbsVal l2 := by
  induction l1 with
  | nil => simp
  | cons x l ih =>
    simp only [List.cons_append, limbsVal_cons, ih, List.length_cons]
    rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add]
    ring_nf

theorem limbsVal_lt (l : List U64) : limbsVal l < 2 ^ (64 * l.length) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [limbsVal_cons, List.length_cons]
    have hx : x.val < 2 ^ 64 := by scalar_tac
    have : 2 ^ (64 * (l.length + 1)) = 2 ^ 64 * 2 ^ (64 * l.length) := by
      rw [← Nat.pow_add]; ring_nf
    rw [this]
    have : limbsVal l + 1 ≤ 2 ^ (64 * l.length) := ih
    nlinarith

/-- Equal values and lengths give equal limb lists. -/
theorem limbsVal_inj {l1 l2 : List U64} (hlen : l1.length = l2.length)
    (h : limbsVal l1 = limbsVal l2) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> simp_all
  | cons x l ih =>
    cases l2 with
    | nil => simp at hlen
    | cons y m =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [limbsVal_cons] at h
      have hx : x.val < 2 ^ 64 := by scalar_tac
      have hy : y.val < 2 ^ 64 := by scalar_tac
      have h1 : x.val = y.val := by omega
      have h2 : limbsVal l = limbsVal m := by omega
      rw [UScalar.eq_of_val_eq h1, ih hlen h2]

/-- The value of a limb array. -/
def arrVal {N : Usize} (a : Std.Array U64 N) : Nat := limbsVal a.val

/-- `arrVal` is injective on `[u64; N]`. -/
theorem arrVal_injective (N : Usize) : Function.Injective (arrVal (N := N)) := by
  intro a b h
  apply Std.Array.ext
  exact limbsVal_inj (by simp) h

end Bridge
