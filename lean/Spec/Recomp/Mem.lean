import Spec.JamPvm.Memory

/-!
# The memory-access exception for one access, page by page (recompiler, group 2b)

Target-neutral. jam-lean's ε^μ (`memoryException`, GP eq. (A.9)) for an access of `n ≤ 4096`
octets at raw index `A`, all read or all written, is decided by at most two pages: that of
`a = A mod 2^32` and that of `(a + n − 1) mod 2^32`. If the first page is inaccessible the
exception is at `a`; otherwise, if the second is, it is at the second page's base, which is the
first octet of the access on that page. This is what the recompiler's slow path computes.

Uses jam-lean only through `Spec.Pvm.memoryException_range`, `exceptionAt` and
`accessible_of_page`.
-/

namespace Spec.Recomp

open PVM Spec.Pvm

/-- `(range n).find? q` is `some k` when `k < n` is the first index where `q` holds. -/
theorem find?_range_eq_some (q : Nat → Bool) {n k : Nat} (hk : k < n) (hq : q k = true)
    (hpre : ∀ j, j < k → q j = false) : (List.range n).find? q = some k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.find?_append]
    rcases Nat.lt_or_ge k n with h | h
    · rw [ih h]; rfl
    · obtain rfl : k = n := by omega
      have : (List.range k).find? q = none := by
        rw [List.find?_eq_none]; intro j hj; simp only [List.mem_range] at hj; simp [hpre j hj]
      rw [this]; simp [hq]

theorem find?_range_eq_none (q : Nat → Bool) {n : Nat} (h : ∀ j, j < n → q j = false) :
    (List.range n).find? q = none := by
  rw [List.find?_eq_none]; intro j hj; simp only [List.mem_range] at hj; simp [h j hj]

/-- The octet at offset `k < n ≤ 4096` of an access at `a < 2^32` is on `a`'s page while it has
    not crossed the page end, and on the page of the last octet after. -/
theorem page_of_offset (a n k : Nat) (ha : a < 2 ^ 32) (hk : k < n) (hn : n ≤ 4096) :
    (a + k) % 2 ^ 32 / 4096 =
      if a % 4096 + k < 4096 then a / 4096 else (a + n - 1) % 2 ^ 32 / 4096 := by
  split <;> omega

/-- **ε^μ of one access, by its two pages.** For `0 < n ≤ 4096`, with `a = A mod 2^32` and
    `a₂ = (a + n − 1) mod 2^32` (the last octet's address):
    * the page of `a` inaccessible: the exception is at `a`;
    * else the page of `a₂` inaccessible: the exception is at that page's base;
    * else none. -/
theorem memoryException_twoPage (μ : Memory) (w : Bool) (A n : Nat) (hn0 : 0 < n)
    (hn : n ≤ 4096) :
    memoryException μ (if w then [] else Exec.indices A n) (if w then Exec.indices A n else []) =
      if accessible μ w (A % 2 ^ 32) = false then exceptionAt (A % 2 ^ 32)
      else if accessible μ w ((A % 2 ^ 32 + n - 1) % 2 ^ 32) = false then
        exceptionAt (4096 * ((A % 2 ^ 32 + n - 1) % 2 ^ 32 / 4096))
      else none := by
  rw [memoryException_range]
  generalize ha' : A % 2 ^ 32 = a
  have ha : a < 2 ^ 32 := ha' ▸ Nat.mod_lt _ (by decide)
  have hAk : ∀ k, (A + k) % 2 ^ 32 = (a + k) % 2 ^ 32 := fun k => by
    rw [← ha']; omega
  simp only [hAk]
  -- accessibility of offset k is that of one of the two pages
  have hacc : ∀ k, k < n → accessible μ w ((a + k) % 2 ^ 32) =
      if a % 4096 + k < 4096 then accessible μ w a
      else accessible μ w ((a + n - 1) % 2 ^ 32) := by
    intro k hk
    have hp := page_of_offset a n k ha hk hn
    split
    · exact accessible_of_page μ w (by rw [hp, if_pos ‹_›])
    · exact accessible_of_page μ w (by rw [hp, if_neg ‹_›])
  by_cases h1 : accessible μ w a = false
  · -- the first offset is bad
    rw [find?_range_eq_some _ hn0 (by rw [hacc 0 hn0, if_pos (by omega), h1]; rfl)
      (fun j hj => absurd hj (by omega))]
    simp only [h1, if_true, Nat.add_zero]
    rw [Nat.mod_eq_of_lt ha]
  · simp only [h1]
    have h1' : accessible μ w a = true := by simpa using h1
    by_cases h2 : accessible μ w ((a + n - 1) % 2 ^ 32) = false
    · -- the first bad offset is the first octet on the second page
      have hcross : 4096 ≤ a % 4096 + (n - 1) := by
        by_contra hc
        have := hacc (n - 1) (by omega)
        rw [if_pos (by omega), h1', show a + (n - 1) = a + n - 1 by omega, h2] at this
        exact absurd this (by decide)
      have hk0 : 4096 - a % 4096 < n := by omega
      rw [find?_range_eq_some _ hk0 ?_ ?_]
      · simp only [h2, if_true]
        congr 1
        omega
      · rw [hacc _ hk0, if_neg (by omega), h2]; rfl
      · intro j hj; rw [hacc j (by omega), if_pos (by omega), h1']; rfl
    · have h2' : accessible μ w ((a + n - 1) % 2 ^ 32) = true := by simpa using h2
      simp only [h2]
      have hnone := find?_range_eq_none (fun k => !accessible μ w ((a + k) % 2 ^ 32)) (n := n)
        (fun j hj => by rw [hacc j hj]; split <;> simp only [h1', h2', Bool.not_true])
      rw [hnone]; simp

end Spec.Recomp
