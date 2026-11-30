import Spec.JamAccumulate.Balance

/-! # The deposit threshold: every account keeps its threshold balance

jam-lean's threshold balance is `minBalance a = B_S + B_I·a_i + B_L·a_o − a_f` (GP eq. `deposits`;
the deposits are the constants `B_S = 100`, `B_I = 10`, `B_L = 1`). `ThresholdInv` says every
account's balance plus supervisor balance covers it; `GratisFit` that every gratis offset is below
$2^{64}$ (`new` decodes it from 8 octets). Together with `BalanceBound` and `FootprintInv`
(`entries.size ≤ items`) they bound every account's storage entries (`acctCap_of`), which discharges
the outer accumulation's `EntriesFit` at every round's state.

All statements are on jam-lean's side. -/

namespace Spec.Acc

open JAM

/-- One account keeps its threshold balance and its gratis offset fits 64 bits. -/
def AcctOK (a : ServiceAccount) : Prop :=
  a.minBalance ≤ a.balance + a.supervisorBalance ∧ a.gratis < 2 ^ 64

/-- **`ThresholdInv`** with **`GratisFit`**: every account is `AcctOK`. -/
def DepositOK (d : Accounts) : Prop := ∀ k a, d.get? k = some a → AcctOK a

/-- **`FootprintInv`**: every account's dictionary has at most `items` entries. -/
def FootprintInv (d : Accounts) : Prop := ∀ k a, d.get? k = some a → a.entries.size ≤ a.items

/-- `AcctOK` is kept when the counts do not grow, the gratis offset is unchanged and the balances do
    not shrink. -/
theorem acctOK_mono {a a' : ServiceAccount} (h : AcctOK a) (hi : a'.items ≤ a.items)
    (ho : a'.octets ≤ a.octets) (hg : a'.gratis = a.gratis)
    (hb : a.balance + a.supervisorBalance ≤ a'.balance + a'.supervisorBalance) : AcctOK a' := by
  unfold AcctOK ServiceAccount.minBalance at *
  rw [hg]
  refine ⟨?_, h.2⟩
  have := h.1
  have h1 : Constants.Cbasedeposit + Constants.Citemdeposit * a'.items + Constants.Cbytedeposit * a'.octets ≤
      Constants.Cbasedeposit + Constants.Citemdeposit * a.items + Constants.Cbytedeposit * a.octets := by
    have := Nat.mul_le_mul_left Constants.Citemdeposit hi
    have := Nat.mul_le_mul_left Constants.Cbytedeposit ho
    omega
  omega

theorem depositOK_insert {d : Accounts} (hd : DepositOK d) (k : Nat) {a : ServiceAccount} (ha : AcctOK a) :
    DepositOK (d.insert k a) := by
  intro k' a' h
  rw [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert] at h
  split at h
  · cases h; exact ha
  · exact hd k' a' (by rw [Std.ExtTreeMap.get?_eq_getElem?]; exact h)

theorem depositOK_erase {d : Accounts} (hd : DepositOK d) (k : Nat) : DepositOK (d.erase k) := by
  intro k' a' h
  rw [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_erase] at h
  split at h
  · cases h
  · exact hd k' a' (by rw [Std.ExtTreeMap.get?_eq_getElem?]; exact h)

/-- **`acctCap_of`**: under the deposit invariants and `BalanceBound`, every account's storage
    entries leave room for any Ψ_A's per-gas term: `10·entries ≤ 10·items ≤ b + b' + a_f < 2^65`, so
    `entries < 3.7·10^18`. -/
theorem acctCap_of (d : Accounts) (hd : DepositOK d) (hf : FootprintInv d) (hb : BalanceBound d) :
    ∀ k a, d.get? k = some a → a.entries.size + (2 ^ 64 - 1) / 2193 < 2 ^ 64 - 1 := by
  intro k a h
  have ⟨h1, h2⟩ := hd k a h
  have h3 := hf k a h
  have h4 := weight_le_total d k a h
  unfold BalanceBound at hb
  unfold weight at h4
  unfold ServiceAccount.minBalance at h1
  simp only [show Constants.Cbasedeposit = 100 from rfl, show Constants.Citemdeposit = 10 from rfl,
    show Constants.Cbytedeposit = 1 from rfl] at h1
  omega

end Spec.Acc
