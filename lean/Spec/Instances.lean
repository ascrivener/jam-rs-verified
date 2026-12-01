import JAM.Model
import JamCrypto.RingVerify081
import Spec.Ring

/-! # The Bandersnatch fields of jam-lean's closed model `JAM.crypto`

The only facts about `JAM.crypto` that `lean/Refines/JamSafrole/Instances.lean` uses: its
Bandersnatch fields are the Thin VRF and the GP v0.8.1 ring VRF under `Reading.vectors`, with the
domain 2048 (`JAM.crypto s`) or any domain `dom` (`JAM.cryptoFor s dom`). -/

namespace Spec.Instances

open JamCrypto

theorem crypto_bsVerify (s : Ring.Srs) (k x m sg : List UInt8) :
    (JAM.crypto s).bsVerify k x m sg = Bandersnatch.Thin.verify k x m sg .vectors := rfl

theorem crypto_bsOut (s : Ring.Srs) (sg : List UInt8) :
    (JAM.crypto s).bsOut sg = Bandersnatch.Thin.vrfOutput sg := rfl

theorem crypto_bsRingRoot (s : Ring.Srs) (keys : List (List UInt8)) :
    (JAM.crypto s).bsRingRoot keys =
      Ring.root s (Ring.keysetSize Ring.domain081) keys (Ring.Consts.v081 .vectors) := rfl

theorem crypto_bsRingVerify (s : Ring.Srs) (r x m p : List UInt8) :
    (JAM.crypto s).bsRingVerify r x m p = Ring.verify081 s (Ring.keysetSize Ring.domain081) r x m p .vectors := rfl

theorem crypto_bsRingOut (s : Ring.Srs) (p : List UInt8) :
    (JAM.crypto s).bsRingOut p = Bandersnatch.Thin.vrfOutput p := rfl

/-! ## `JAM.cryptoFor s dom`: the ring domain as a parameter -/

theorem cryptoFor_bsVerify (s : Ring.Srs) (dom : Nat) (k x m sg : List UInt8) :
    (JAM.cryptoFor s dom).bsVerify k x m sg = Bandersnatch.Thin.verify k x m sg .vectors := rfl

theorem cryptoFor_bsOut (s : Ring.Srs) (dom : Nat) (sg : List UInt8) :
    (JAM.cryptoFor s dom).bsOut sg = Bandersnatch.Thin.vrfOutput sg := rfl

theorem cryptoFor_bsRingRoot (s : Ring.Srs) (dom : Nat) (keys : List (List UInt8)) :
    (JAM.cryptoFor s dom).bsRingRoot keys =
      Ring.root s (Ring.keysetSize dom) keys (Ring.Consts.v081 .vectors) := rfl

theorem cryptoFor_bsRingVerify (s : Ring.Srs) (dom : Nat) (r x m p : List UInt8) :
    (JAM.cryptoFor s dom).bsRingVerify r x m p = Ring.verify081 s (Ring.keysetSize dom) r x m p .vectors := rfl

theorem cryptoFor_bsRingOut (s : Ring.Srs) (dom : Nat) (p : List UInt8) :
    (JAM.cryptoFor s dom).bsRingOut p = Bandersnatch.Thin.vrfOutput p := rfl

/-- `JAM.crypto s` is `JAM.cryptoFor s` at the domain 2048 (jam-lean's `JAM.crypto_eq_cryptoFor`). -/
theorem crypto_eq_cryptoFor_2048 (s : Ring.Srs) : JAM.crypto s = JAM.cryptoFor s 2048 := rfl

/-- The ring size of the domain `dom`, as a domain again: `domainSize (keysetSize dom) = nextPow2 dom`. -/
theorem domainSize_keysetSize (dom : Nat) (h : 257 ≤ dom) :
    Ring.domainSize (Ring.keysetSize dom) = Ring.nextPow2 dom := by
  rw [Spec.Ring.domainSize_eq, Spec.Ring.keysetSize_eq]; congr 1; omega

/-! ## Bounds on `nextPow2` and `domainSize` -/

private theorem iter_pow2 (m : Nat) (hm : m ≤ 2 ^ 16) :
    ∀ k p, (∃ j, j ≤ 16 ∧ p = 2 ^ j) →
      ∃ j, j ≤ 16 ∧ (fun p => if p < m then 2 * p else p)^[k] p = 2 ^ j := by
  intro k
  induction k with
  | zero => intro p hp; exact hp
  | succ k ih =>
    intro p ⟨j, hj, hp⟩
    rw [Function.iterate_succ_apply]
    apply ih
    by_cases h : p < m
    · simp only [h, ite_true]
      have hj' : j < 16 := by
        by_contra hc
        have : 2 ^ 16 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      exact ⟨j + 1, by omega, by rw [hp, Nat.pow_succ]; ring⟩
    · simp only [h, ite_false]; exact ⟨j, hj, hp⟩

private theorem iter_min (m : Nat) :
    ∀ k p, min m (p * 2 ^ k) ≤ (fun p => if p < m then 2 * p else p)^[k] p := by
  intro k
  induction k with
  | zero => intro p; simp
  | succ k ih =>
    intro p
    rw [Function.iterate_succ_apply]
    by_cases h : p < m
    · simp only [h, ite_true]
      have := ih (2 * p)
      rw [show 2 * p * 2 ^ k = p * 2 ^ (k + 1) by rw [Nat.pow_succ]; ring] at this
      exact this
    · simp only [h, ite_false]
      have hfix : (fun p => if p < m then 2 * p else p)^[k] p = p :=
        Function.iterate_fixed (by simp [h]) k
      rw [hfix]; omega

/-- `nextPow2 m` is at least `m`. -/
theorem le_nextPow2 (m : Nat) : m ≤ Ring.nextPow2 m := by
  rw [Spec.Ring.nextPow2_eq]
  have h1 := iter_min m (m.log2 + 2) 1
  have h2 : m < 2 ^ (m.log2 + 2) :=
    Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  omega

/-- `nextPow2 m` is at most `2^16` when `m` is. -/
theorem nextPow2_le (m : Nat) (hm : m ≤ 2 ^ 16) : Ring.nextPow2 m ≤ 2 ^ 16 := by
  rw [Spec.Ring.nextPow2_eq]
  obtain ⟨j, hj, he⟩ := iter_pow2 m hm (m.log2 + 2) 1 ⟨0, by omega, by norm_num⟩
  rw [he]; exact Nat.pow_le_pow_right (by norm_num) hj

/-- The ring domain of `n` keys lies in `[257, 2^16]` when `n + 257 ≤ 2^16`. This is what the
    ring VRF instance needs of `dom` (`Refines.JamSafrole.ring_refines`'s `hdom`), for the chain's
    `dom = domainSize (3 · C)` (C the core count). -/
theorem domainSize_bounds (n : Nat) (h : n + 257 ≤ 2 ^ 16) :
    257 ≤ Ring.domainSize n ∧ Ring.domainSize n ≤ 2 ^ 16 := by
  rw [Spec.Ring.domainSize_eq]
  have := le_nextPow2 (n + 4 + 253)
  exact ⟨by omega, nextPow2_le _ (by omega)⟩

theorem domainSize_bounds_tiny :
    257 ≤ Ring.domainSize (3 * JAM.Params.tiny.coreCount) ∧
      Ring.domainSize (3 * JAM.Params.tiny.coreCount) ≤ 2 ^ 16 :=
  domainSize_bounds _ (by decide)

theorem domainSize_bounds_fuzz :
    257 ≤ Ring.domainSize (3 * JAM.Params.fuzz.coreCount) ∧
      Ring.domainSize (3 * JAM.Params.fuzz.coreCount) ≤ 2 ^ 16 :=
  domainSize_bounds _ (by decide)

theorem domainSize_bounds_full :
    257 ≤ Ring.domainSize (3 * JAM.Params.full.coreCount) ∧
      Ring.domainSize (3 * JAM.Params.full.coreCount) ≤ 2 ^ 16 :=
  domainSize_bounds _ (by decide)

end Spec.Instances
