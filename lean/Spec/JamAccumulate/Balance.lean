import JAM.Accumulate

/-! # `BalanceBound`: the total balance is below $2^{64}$ (Adam's D2)

The Rust holds balances as `u64`. jam-lean's are unbounded naturals, and nothing in GP v0.8.1 rules out
overflow at the credits of `eject`, `transfer` and $\Psi_A$'s incoming transfers (findings F5).
Adam's decision D2 (2026-11-29): the theorems assume `BalanceBound`, the total of every account's
balance and supervisor balance below $2^{64}$, and a conservation theorem about jam-lean's
accumulation discharges it. Each host function that moves balance returns `BalanceBound` of its
result. -/

namespace Spec.Acc

open JAM

/-- An account's balance and supervisor balance together. -/
def weight (a : ServiceAccount) : Nat := a.balance + a.supervisorBalance

/-- The total balance of the accounts. -/
def total (d : Accounts) : Nat := (d.toList.map fun p => weight p.2).sum

/-- $\sum_a (a_b + a_{b'}) < 2^{64}$. -/
def BalanceBound (d : Accounts) : Prop := total d < 2 ^ 64

theorem nodup_toList (d : Accounts) : d.toList.Nodup := by
  have h := Std.ExtTreeMap.distinct_keys_toList (t := d)
  refine h.imp ?_
  intro a b hab heq
  exact hab (by rw [heq]; exact Nat.compare_eq_eq.mpr rfl)

/-- Splitting out the entry at `k`: the accounts are that entry and the rest. -/
theorem toList_perm_erase (d : Accounts) (k : Nat) :
    d.toList.Perm (match d.get? k with
      | some a => (k, a) :: (d.erase k).toList
      | none => (d.erase k).toList) := by
  have hn1 := nodup_toList d
  have hn2 := nodup_toList (d.erase k)
  cases hk : d.get? k with
  | none =>
    rw [List.perm_ext_iff_of_nodup hn1 hn2]
    rintro ⟨q, v⟩
    simp only [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]
    split
    · rename_i h
      have : k = q := Nat.compare_eq_eq.mp h
      subst this
      rw [Std.ExtTreeMap.get?_eq_getElem?] at hk
      simp [hk]
    · rfl
  | some a =>
    have hn3 : ((k, a) :: (d.erase k).toList).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, hn2⟩
      intro hm
      rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase] at hm
      simp at hm
    rw [List.perm_ext_iff_of_nodup hn1 hn3]
    rintro ⟨q, v⟩
    simp only [List.mem_cons, Prod.mk.injEq, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some,
      Std.ExtTreeMap.getElem?_erase]
    rw [Std.ExtTreeMap.get?_eq_getElem?] at hk
    by_cases hq : k = q
    · subst hq; simp [hk, eq_comm]
    · have : compare k q ≠ .eq := fun h => hq (Nat.compare_eq_eq.mp h)
      simp [this, Ne.symm hq]

theorem total_split (d : Accounts) (k : Nat) :
    total d = (match d.get? k with | some a => weight a | none => 0) + total (d.erase k) := by
  have hp := (toList_perm_erase d k).map (fun p => weight p.2)
  unfold total
  rw [List.Perm.sum_nat hp]
  cases d.get? k <;> simp

theorem erase_insert_same (d : Accounts) (k : Nat) (v : ServiceAccount) :
    (d.insert k v).erase k = d.erase k := by
  apply Std.ExtTreeMap.ext_getElem?
  intro q
  simp only [Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_insert]
  split <;> rfl

/-- The total after `insert k v`: the old entry at `k` (if any) replaced by `v`. -/
theorem total_insert (d : Accounts) (k : Nat) (v : ServiceAccount) :
    total (d.insert k v) + (match d.get? k with | some a => weight a | none => 0) = total d + weight v := by
  rw [total_split (d.insert k v) k, total_split d k, erase_insert_same]
  have : (d.insert k v).get? k = some v := by
    rw [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert]; simp
  rw [this]
  dsimp only
  omega

/-- The total after `erase k`. -/
theorem total_erase (d : Accounts) (k : Nat) :
    total (d.erase k) + (match d.get? k with | some a => weight a | none => 0) = total d := by
  rw [total_split d k]; omega

/-- An account's weight is at most the total. -/
theorem weight_le_total (d : Accounts) (k : Nat) (a : ServiceAccount) (h : d.get? k = some a) :
    weight a ≤ total d := by
  rw [total_split d k, h]; dsimp only; omega

/-- Two different accounts' weights together are at most the total. -/
theorem weight_two_le_total (d : Accounts) (k₁ k₂ : Nat) (a₁ a₂ : ServiceAccount) (hne : k₁ ≠ k₂)
    (h₁ : d.get? k₁ = some a₁) (h₂ : d.get? k₂ = some a₂) : weight a₁ + weight a₂ ≤ total d := by
  rw [total_split d k₁, h₁]
  have : (d.erase k₁).get? k₂ = some a₂ := by
    rw [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_erase]
    have : compare k₁ k₂ ≠ .eq := fun h => hne (Nat.compare_eq_eq.mp h)
    simp only [this, ↓reduceIte, ← Std.ExtTreeMap.get?_eq_getElem?, h₂]
  have := weight_le_total _ _ _ this
  dsimp only; omega

end Spec.Acc
