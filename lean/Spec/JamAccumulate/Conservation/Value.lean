import Spec.JamAccumulate.Conservation.Merge

/-! # Conservation: the value of a dictionary under single-key updates

`cAt d e P k` is what key `k` contributes to `oldPart d e P + newPart d e`: its weight if `k` is not an
account of `e` (a new account) or is one selected by `P`, else 0. `value_update`: changing `d` at one
key changes the sum by the change in that key's contribution. -/

namespace Spec.Acc

open JAM PVM AccHost

/-- What key `k` contributes to `oldPart d e P + newPart d e`. -/
def cAt (d : Accounts) (e : PartialState) (P : Nat → Bool) (k : Nat) : Nat :=
  if e.accounts.contains k then (if P k then wAt d k else 0) else wAt d k

theorem erase_eq_of_agree {d d' : Accounts} {k : Nat} (h : ∀ q, q ≠ k → d'.get? q = d.get? q) :
    d'.erase k = d.erase k := by
  apply Std.ExtTreeMap.ext_getElem?
  intro q
  rw [Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_erase]
  by_cases e : q = k
  · subst e; simp
  · have : ¬ compare k q = .eq := fun h' => e (Nat.compare_eq_eq.mp h').symm
    simp only [this, ↓reduceIte, ← Std.ExtTreeMap.get?_eq_getElem?]
    exact h q e

theorem keys_nodup (d : Accounts) : d.keys.Nodup := by
  have := Std.ExtTreeMap.distinct_keys (t := d)
  exact this.imp (fun h => by simpa [Nat.compare_eq_eq] using h)

theorem sum_split_at (L : List Nat) (hL : L.Nodup) (f : Nat → Nat) (k : Nat) :
    (L.map f).sum = (if k ∈ L then f k else 0) + (L.map fun q => if q = k then 0 else f q).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.nodup_cons] at hL
    simp only [List.map_cons, List.sum_cons, List.mem_cons]
    rw [ih hL.2]
    by_cases hx : x = k
    · subst hx
      have : (L.map fun q => if q = x then 0 else f q) = L.map f := by
        apply List.map_congr_left; intro q hq; have : q ≠ x := fun h => hL.1 (h ▸ hq); simp [this]
      have h2 : (L.map fun q => if q = x then 0 else f q).sum = (L.map f).sum := by rw [this]
      simp only [true_or, ↓reduceIte, hL.1]
      first
        | done
        | (rw [ih hL.2] at h2; simp only [hL.1, ↓reduceIte, Nat.zero_add] at h2; omega)
    · simp only [hx, ↓reduceIte]
      by_cases hk : k ∈ L
      · have : x = k ∨ k ∈ L := Or.inr hk
        simp only [show (k = x) = False from propext ⟨fun h => hx h.symm, False.elim⟩, false_or, hk, ↓reduceIte]
        omega
      · simp only [show (k = x) = False from propext ⟨fun h => hx h.symm, False.elim⟩, false_or, hk, ↓reduceIte]
        omega

theorem oldPart_split (d : Accounts) (e : PartialState) (P : Nat → Bool) (k : Nat) :
    oldPart d e P = (if e.accounts.contains k ∧ P k = true then wAt d k else 0) +
      ((e.accounts.keys.filter P).map fun q => if q = k then 0 else wAt d q).sum := by
  unfold oldPart
  rw [sum_split_at _ ((keys_nodup _).filter _) (wAt d) k]
  congr 1
  have : k ∈ e.accounts.keys.filter P ↔ (e.accounts.contains k ∧ P k = true) := by
    simp only [List.mem_filter, Std.ExtTreeMap.mem_keys, Std.ExtTreeMap.mem_iff_contains]
  by_cases h : e.accounts.contains k ∧ P k = true
  · simp [this.mpr h, h]
  · simp only [h, ↓reduceIte, show ¬ k ∈ e.accounts.keys.filter P from fun h' => h (this.mp h')]

/-- **Changing `d` at one key** changes `oldPart + newPart` by the change in that key's contribution. -/
theorem value_update (d d' : Accounts) (e : PartialState) (P : Nat → Bool) (k : Nat)
    (h : ∀ q, q ≠ k → d'.get? q = d.get? q) :
    oldPart d' e P + newPart d' e + cAt d e P k = oldPart d e P + newPart d e + cAt d' e P k := by
  rw [oldPart_split d' e P k, oldPart_split d e P k, newPart_split d' e k, newPart_split d e k,
    erase_eq_of_agree h]
  have hm : ((e.accounts.keys.filter P).map fun q => if q = k then 0 else wAt d' q) =
      ((e.accounts.keys.filter P).map fun q => if q = k then 0 else wAt d q) := by
    apply List.map_congr_left; intro q _
    by_cases hq : q = k
    · simp [hq]
    · simp only [hq, ↓reduceIte]; exact W_of_get (h q hq)
  rw [hm]
  unfold cAt
  by_cases he : e.accounts.contains k <;> by_cases hp : P k = true <;> simp [he, hp] <;> omega

theorem wAt_insert_self (d : Accounts) (k : Nat) (a : ServiceAccount) : wAt (d.insert k a) k = weight a := by
  unfold wAt; rw [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert_self]

theorem get_insert_ne (d : Accounts) (k q : Nat) (a : ServiceAccount) (h : q ≠ k) :
    (d.insert k a).get? q = d.get? q := by
  rw [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.get?_eq_getElem?]
  have : ¬ compare k q = .eq := fun h' => h (Nat.compare_eq_eq.mp h').symm
  simp [this]

theorem get_erase_ne (d : Accounts) (k q : Nat) (h : q ≠ k) : (d.erase k).get? q = d.get? q := by
  rw [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.get?_eq_getElem?]
  have : ¬ compare k q = .eq := fun h' => h (Nat.compare_eq_eq.mp h').symm
  simp [this]

theorem get_erase_self (d : Accounts) (k : Nat) : (d.erase k).get? k = none := by
  rw [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_erase]; simp

theorem get_insert_self (d : Accounts) (k : Nat) (a : ServiceAccount) : (d.insert k a).get? k = some a := by
  rw [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert_self]

/-- Inserting at `k` an account of the same weight leaves the value unchanged. -/
theorem value_insert_same (d : Accounts) (e : PartialState) (P : Nat → Bool) (k : Nat) (a a' : ServiceAccount)
    (hk : d.get? k = some a) (hw : weight a' = weight a) :
    oldPart (d.insert k a') e P + newPart (d.insert k a') e = oldPart d e P + newPart d e := by
  have := value_update d (d.insert k a') e P k (fun q hq => get_insert_ne d k q a' hq)
  have h1 : cAt d e P k = cAt (d.insert k a') e P k := by
    unfold cAt; rw [wAt_insert_self, hw]; unfold wAt; rw [hk]
  omega

end Spec.Acc
