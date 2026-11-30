import JAM.Accumulate

/-! # `checkId` finds a free id when the dictionary has room

`checkId d f i` walks the cycle `i, nxt i, nxt (nxt i), …` through the id range `[S, S + N)`
(`S = Cminpublicindex`, `N = 2^32 − 2^8 − S`) for at most `f` steps. The candidates are pairwise
distinct within `N` steps, so with `f = |d| + 1 ≤ N` not all of them can be keys of `d`. -/

namespace Spec.Acc

open JAM

/-- Excludes the case GP leaves undefined (id range full; check() does not terminate); findings F8, upstream note jam-lean v0.8.1-A77.
    The dictionary has room for `new`'s id searches: |d| + 43 ≤ N = 2^32 − 2^8 − S. (`new`'s search for the next
    id starts 42 past the id being inserted, so it must succeed within N − 42 steps.) -/
def IdRoom (d : Accounts) : Prop := d.size + 43 ≤ 2 ^ 32 - 2 ^ 8 - Constants.Cminpublicindex

/-- One step of `checkId`'s search, written on offsets. -/
private theorem step_eq (a : Nat) :
    (Constants.Cminpublicindex + a % (2 ^ 32 - 2 ^ 8 - Constants.Cminpublicindex) - Constants.Cminpublicindex + 1)
        % (2 ^ 32 - 2 ^ 8 - Constants.Cminpublicindex) + Constants.Cminpublicindex
      = Constants.Cminpublicindex + (a + 1) % (2 ^ 32 - 2 ^ 8 - Constants.Cminpublicindex) := by
  simp only [Constants.Cminpublicindex]
  omega

/-- `checkId` returns the `k`-th candidate for some `k ≤ fuel`, all earlier candidates being keys. -/
private theorem checkId_eq_cand (d : Accounts) (f a : Nat) :
    ∃ k ≤ f, checkId d f (Constants.Cminpublicindex + a % (2 ^ 32 - 2 ^ 8 - Constants.Cminpublicindex))
      = Constants.Cminpublicindex + (a + k) % (2 ^ 32 - 2 ^ 8 - Constants.Cminpublicindex) ∧
      ∀ j < k, d.contains (Constants.Cminpublicindex + (a + j) % (2 ^ 32 - 2 ^ 8 - Constants.Cminpublicindex)) = true := by
  induction f generalizing a with
  | zero => exact ⟨0, Nat.le_refl _, by simp [checkId], fun j hj => by omega⟩
  | succ f ih =>
    simp only [checkId]
    split
    · rename_i hc
      rw [step_eq]
      obtain ⟨k, hk, he, hall⟩ := ih (a + 1)
      refine ⟨k + 1, by omega, by rw [he]; congr 2; omega, ?_⟩
      intro j hj
      cases j with
      | zero => simpa using hc
      | succ j =>
        have := hall j (by omega)
        rwa [show a + 1 + j = a + (j + 1) by omega] at this
    · exact ⟨0, Nat.zero_le _, by simp, fun j hj => by omega⟩

/-- If `checkId`'s result is a key, every candidate before the fuel ran out was a key. -/
private theorem checkId_contains (d : Accounts) (f a : Nat)
    (h : d.contains (checkId d f (Constants.Cminpublicindex + a % (2 ^ 32 - 2 ^ 8 - Constants.Cminpublicindex))) = true) :
    ∀ k < f, d.contains (Constants.Cminpublicindex + (a + k) % (2 ^ 32 - 2 ^ 8 - Constants.Cminpublicindex)) = true := by
  induction f generalizing a with
  | zero => intro k hk; omega
  | succ f ih =>
    simp only [checkId] at h
    split at h
    · rename_i hc
      rw [step_eq] at h
      intro k hk
      cases k with
      | zero => simpa using hc
      | succ k =>
        have := ih (a + 1) h k (by omega)
        rwa [show a + 1 + k = a + (k + 1) by omega] at this
    · simp_all

/-- `f` candidates (with `f ≤ N`) that are all keys force `f ≤ |d|`. -/
private theorem fuel_le_size (d : Accounts) (f a : Nat) (hf : f ≤ 2 ^ 32 - 2 ^ 8 - Constants.Cminpublicindex)
    (h : ∀ k < f, d.contains (Constants.Cminpublicindex + (a + k) % (2 ^ 32 - 2 ^ 8 - Constants.Cminpublicindex)) = true) :
    f ≤ d.size := by
  let c : Nat → Nat := fun k => Constants.Cminpublicindex + (a + k) % (2 ^ 32 - 2 ^ 8 - Constants.Cminpublicindex)
  have hnd : ((List.range f).map c).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    refine List.nodup_range.imp_of_mem ?_
    intro x y hx hy hne hxy
    simp only [List.mem_range] at hx hy
    simp only [c, Constants.Cminpublicindex] at hxy hf
    omega
  have hsub : (List.range f).map c ⊆ d.keys := by
    intro y hy
    simp only [List.mem_map, List.mem_range] at hy
    obtain ⟨k, hk, rfl⟩ := hy
    rw [Std.ExtTreeMap.mem_keys]
    exact Std.ExtTreeMap.mem_iff_contains.mpr (h k hk)
  have := hnd.length_le_of_subset hsub
  simpa using this

/-- checkId's result is in the id range whenever its start is. -/
theorem checkId_range (d : Accounts) (fuel i : Nat)
    (hi : Constants.Cminpublicindex ≤ i ∧ i < Constants.Cminpublicindex + (2 ^ 32 - 2 ^ 8 - Constants.Cminpublicindex)) :
    Constants.Cminpublicindex ≤ checkId d fuel i ∧
      checkId d fuel i < Constants.Cminpublicindex + (2 ^ 32 - 2 ^ 8 - Constants.Cminpublicindex) := by
  have hi' : i = Constants.Cminpublicindex + (i - Constants.Cminpublicindex) % (2 ^ 32 - 2 ^ 8 - Constants.Cminpublicindex) := by
    simp only [Constants.Cminpublicindex] at hi ⊢; omega
  obtain ⟨k, -, he, -⟩ := checkId_eq_cand d fuel (i - Constants.Cminpublicindex)
  rw [← hi'] at he
  rw [he]
  simp only [Constants.Cminpublicindex]
  omega

/-- With room, the search from any id in range returns a free id. -/
theorem checkId_free (d : Accounts) (h : IdRoom d) (i : Nat)
    (hi : Constants.Cminpublicindex ≤ i ∧ i < Constants.Cminpublicindex + (2 ^ 32 - 2 ^ 8 - Constants.Cminpublicindex)) :
    d.contains (checkId d (d.size + 1) i) = false := by
  have hi' : i = Constants.Cminpublicindex + (i - Constants.Cminpublicindex) % (2 ^ 32 - 2 ^ 8 - Constants.Cminpublicindex) := by
    simp only [Constants.Cminpublicindex] at hi ⊢; omega
  cases hc : d.contains (checkId d (d.size + 1) i) with
  | false => rfl
  | true =>
    rw [hi'] at hc
    have := fuel_le_size d _ _ (by unfold IdRoom at h; omega) (checkId_contains d _ _ hc)
    omega

/-- With room, the search starting 42 past a free id `x` (in range) returns a free id other than `x`. -/
theorem checkId_free_ne (d : Accounts) (h : IdRoom d) (x : Nat)
    (hx : Constants.Cminpublicindex ≤ x ∧ x < Constants.Cminpublicindex + (2 ^ 32 - 2 ^ 8 - Constants.Cminpublicindex))
    (_hfree : d.contains x = false) :
    d.contains (checkId d (d.size + 1)
        (Constants.Cminpublicindex + (x - Constants.Cminpublicindex + 42) % (2 ^ 32 - Constants.Cminpublicindex - 2 ^ 8))) = false ∧
      checkId d (d.size + 1)
        (Constants.Cminpublicindex + (x - Constants.Cminpublicindex + 42) % (2 ^ 32 - Constants.Cminpublicindex - 2 ^ 8)) ≠ x := by
  have hN : (2 ^ 32 - Constants.Cminpublicindex - 2 ^ 8) = 2 ^ 32 - 2 ^ 8 - Constants.Cminpublicindex := by
    simp only [Constants.Cminpublicindex]
  rw [hN]
  refine ⟨?_, ?_⟩
  · cases hc : d.contains (checkId d (d.size + 1)
        (Constants.Cminpublicindex + (x - Constants.Cminpublicindex + 42) % (2 ^ 32 - 2 ^ 8 - Constants.Cminpublicindex))) with
    | false => rfl
    | true =>
      have := fuel_le_size d _ _ (by unfold IdRoom at h; omega) (checkId_contains d _ _ hc)
      omega
  · obtain ⟨k, hk, he, hall⟩ := checkId_eq_cand d (d.size + 1) (x - Constants.Cminpublicindex + 42)
    unfold IdRoom at h
    have hks := fuel_le_size d k _ (by omega) hall
    rw [he]
    clear he hall
    have hS : Constants.Cminpublicindex = 65536 := rfl
    rw [hS] at hx h ⊢
    intro heq
    have h1 : (x - 65536 + 42 + k) % (2 ^ 32 - 2 ^ 8 - 65536) = x - 65536 := by omega
    have h2 := Nat.div_add_mod (x - 65536 + 42 + k) (2 ^ 32 - 2 ^ 8 - 65536)
    rw [h1] at h2
    omega

end Spec.Acc
