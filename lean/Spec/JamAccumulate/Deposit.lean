import Spec.JamAccumulate.Balance
import Spec.JamAccumulate.Dispatch
import Spec.JamAccumulate.ProvideInv
import Spec.JamCodec

/-! # The deposit threshold: every account keeps its threshold balance

jam-lean's threshold balance is `minBalance a = B_S + B_I·a_i + B_L·a_o − a_f` (GP eq. `deposits`;
the deposits are the constants `B_S = 100`, `B_I = 10`, `B_L = 1`). `ThresholdInv` says every
account's balance plus supervisor balance covers it; `GratisFit` that every gratis offset is below
$2^{64}$ (`new` decodes it from 8 octets). Together with `BalanceBound` and `FootprintInv`
(`entries.size ≤ items`) they bound every account's storage entries (`acctCap_of`), which discharges
the outer accumulation's `EntriesFit` at every round's state.

All statements are on jam-lean's side. -/

namespace Spec.Acc

open JAM JAM.AccHost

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

/-! ## Account operations -/

theorem acctOK_of_overFull {a a' : ServiceAccount} (h : AcctOK a) (hg : a'.gratis = a.gratis)
    (ho : overFull a' = false) : AcctOK a' := by
  unfold overFull at ho
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt, Nat.not_le] at ho
  exact ⟨ho.1.1, by rw [hg]; exact h.2⟩

theorem requestSet_some {a : ServiceAccount} {h : List UInt8} {z : Nat} {l : List Nat}
    (hq : a.requestGet h z = some l) (t : List Nat) :
    (a.requestSet h z t).items = a.items ∧ (a.requestSet h z t).octets = a.octets ∧
    (a.requestSet h z t).gratis = a.gratis ∧ (a.requestSet h z t).balance = a.balance ∧
    (a.requestSet h z t).supervisorBalance = a.supervisorBalance := by
  unfold ServiceAccount.requestSet; rw [hq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem requestErase_le (a : ServiceAccount) (h : List UInt8) (z : Nat) :
    (a.requestErase h z).items ≤ a.items ∧ (a.requestErase h z).octets ≤ a.octets ∧
    (a.requestErase h z).gratis = a.gratis ∧ (a.requestErase h z).balance = a.balance ∧
    (a.requestErase h z).supervisorBalance = a.supervisorBalance := by
  unfold ServiceAccount.requestErase
  split
  · exact ⟨Nat.sub_le _ _, Nat.sub_le _ _, rfl, rfl, rfl⟩
  · exact ⟨Nat.le_refl _, Nat.le_refl _, rfl, rfl, rfl⟩

theorem forgetAccount_ok {a a' : ServiceAccount} {h : List UInt8} {z slot period : Nat} (ha : AcctOK a)
    (hf : forgetAccount a h z slot period = some a') : AcctOK a' := by
  unfold forgetAccount at hf
  dsimp only at hf
  split at hf
  · cases hf
    obtain ⟨e1, e2, e3, e4, e5⟩ := requestErase_le a h z
    exact acctOK_mono ha e1 e2 e3 (Nat.le_of_eq (by rw [e4, e5]))
  · split at hf
    · cases hf
      obtain ⟨e1, e2, e3, e4, e5⟩ := requestErase_le a h z
      exact acctOK_mono ha e1 e2 e3 (Nat.le_of_eq (by simp only []; rw [e4, e5]))
    · cases hf
  · rename_i hq
    cases hf
    obtain ⟨e1, e2, e3, e4, e5⟩ := requestSet_some hq _
    exact acctOK_mono ha (Nat.le_of_eq e1) (Nat.le_of_eq e2) e3 (Nat.le_of_eq (by rw [e4, e5]))
  · rename_i hq
    split at hf
    · cases hf
      obtain ⟨e1, e2, e3, e4, e5⟩ := requestSet_some hq _
      exact acctOK_mono ha (Nat.le_of_eq e1) (Nat.le_of_eq e2) e3 (Nat.le_of_eq (by rw [e4, e5]))
    · cases hf
  · cases hf

/-! ## Host calls on $x$ -/

theorem putAcct_dep {X : Implications} (hd : DepositOK X.state.accounts) (D : Nat) {a : ServiceAccount}
    (ha : AcctOK a) : DepositOK (putAcct X D a).state.accounts := by
  rw [putAcct_eq]; exact depositOK_insert hd D ha

theorem writeStep_dep (X : Implications) (D : Nat) (k v : List UInt8) (hd : DepositOK X.state.accounts) :
    DepositOK (writeStep X D k v).2.state.accounts := by
  unfold writeStep
  cases hD : X.state.accounts.get? D with
  | none => exact hd
  | some a =>
    dsimp only
    split
    · exact hd
    · split
      · exact hd
      · rename_i ho
        refine putAcct_dep hd D (acctOK_of_overFull (hd D a hD) ?_ (by simpa using ho))
        unfold ServiceAccount.storageWrite; dsimp only; split <;> split <;> rfl

theorem upgradeStep_dep (X : Implications) (D : Nat) (h : List UInt8) (g m : Nat)
    (hd : DepositOK X.state.accounts) : DepositOK (upgradeStep X D h g m).2.state.accounts := by
  unfold upgradeStep
  cases hD : X.state.accounts.get? D with
  | none => exact hd
  | some a =>
    dsimp only
    split
    · exact hd
    · exact putAcct_dep hd D (acctOK_mono (hd D a hD) (Nat.le_refl _) (Nat.le_refl _) rfl (Nat.le_refl _))

theorem supervisorStep_dep (X : Implications) (D U : Nat) (hd : DepositOK X.state.accounts) :
    DepositOK (supervisorStep X D U).2.state.accounts := by
  unfold supervisorStep
  cases hD : X.state.accounts.get? D with
  | none => cases X.state.accounts.get? U <;> exact hd
  | some a =>
    cases X.state.accounts.get? U with
    | none => exact hd
    | some ua =>
      dsimp only
      split
      · exact hd
      · exact putAcct_dep hd D (acctOK_mono (hd D a hD) (Nat.le_refl _) (Nat.le_refl _) rfl (Nat.le_refl _))

theorem ejectStep_dep (X : Implications) (D slot : Nat) (hd : DepositOK X.state.accounts)
    (hs : (X.state.accounts.get? X.id).isSome) : DepositOK (ejectStep X D slot).2.state.accounts := by
  unfold ejectStep
  cases hD : X.state.accounts.get? D with
  | none => exact hd
  | some da =>
    dsimp only
    split
    · exact hd
    · obtain ⟨sa, hsa⟩ := Option.isSome_iff_exists.mp hs
      have hself : X.self = sa := by
        rw [self_eq, Std.ExtTreeMap.getD_eq_getD_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?, hsa]; rfl
      rw [hself]
      refine depositOK_insert (depositOK_erase hd D) X.id ?_
      exact acctOK_mono (hd X.id sa hsa) (Nat.le_refl _) (Nat.le_refl _) rfl (by simp only []; omega)

theorem requestSet_gratis' (a : ServiceAccount) (h : List UInt8) (z : Nat) (t : List Nat) :
    (a.requestSet h z t).gratis = a.gratis := by
  unfold ServiceAccount.requestSet; dsimp only; try (split <;> rfl)

theorem solicitStep_dep (X : Implications) (D : Nat) (h : List UInt8) (z slot : Nat)
    (hd : DepositOK X.state.accounts) : DepositOK (solicitStep X D h z slot).2.state.accounts := by
  unfold solicitStep
  cases hD : X.state.accounts.get? D with
  | none => exact hd
  | some a =>
    dsimp only
    cases solicitHistory (a.requestGet h z) slot with
    | none => exact hd
    | some t =>
      dsimp only
      split
      · exact hd
      · split
        · exact hd
        · rename_i ho
          refine putAcct_dep hd D (acctOK_of_overFull (hd D a hD) ?_ (by simpa using ho))
          exact requestSet_gratis' a h z t

theorem forgetStep_dep (X : Implications) (D : Nat) (h : List UInt8) (z slot period : Nat)
    (hd : DepositOK X.state.accounts) : DepositOK (forgetStep X D h z slot period).2.state.accounts := by
  unfold forgetStep
  cases hD : X.state.accounts.get? D with
  | none => exact hd
  | some a =>
    dsimp only
    cases hf : forgetAccount a h z slot period with
    | none => exact hd
    | some a' =>
      dsimp only
      split
      · exact hd
      · exact putAcct_dep hd D (forgetAccount_ok (hd D a hD) hf)


theorem decodeLE_take8_lt (e : List UInt8) : PVM.Num.decodeLE (e.take 8) < 2 ^ 64 := by
  have h1 := Spec.Codec.decodeLE_lt (e.take 8)
  have h2 : (e.take 8).length ≤ 8 := by rw [List.length_take]; exact Nat.min_le_left _ _
  have h3 : (256 : Nat) ^ (e.take 8).length ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) h2
  have : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  omega

theorem newStep_dep (X : Implications) (slot s i mode : Nat) (e : List UInt8)
    (hd : DepositOK X.state.accounts) : DepositOK (newStep X slot s i mode e).2.state.accounts := by
  unfold newStep
  dsimp only
  split
  · exact hd
  · cases hS : X.state.accounts.get? s with
    | none => exact hd
    | some sa =>
      dsimp only
      generalize hA0 : ServiceAccount.requestSet _ _ _ [] = a0
      have hg0 : a0.gratis < 2 ^ 64 := by rw [← hA0, requestSet_gratis']; exact decodeLE_take8_lt _
      generalize hT : a0.minBalance = t
      have hnew : ∀ b, b ≤ t → AcctOK { a0 with balance := b, supervisorBalance := t - b } := by
        intro b hb
        refine ⟨?_, hg0⟩
        show a0.minBalance ≤ b + (t - b)
        omega
      by_cases hF : mode = 0 ∨ mode = 2
      · simp only [hF, if_true]
        split
        · exact hd
        · split
          · exact hd
          · rename_i hC
            split
            · exact hd
            · split
              all_goals
                rw [putAcct_eq]
                refine depositOK_insert (depositOK_insert hd _ (hnew _ ?_)) _ ⟨?_, (hd s sa hS).2⟩
                · split <;> omega
                · simp only [not_or, Int.not_lt] at hC
                  show sa.minBalance ≤ (↑sa.balance - ↑t : Int).toNat + (↑sa.supervisorBalance : Int).toNat
                  omega
      · simp only [hF, if_false]
        split
        · exact hd
        · split
          · exact hd
          · rename_i hC
            split
            · exact hd
            · split
              all_goals
                rw [putAcct_eq]
                refine depositOK_insert (depositOK_insert hd _ (hnew _ ?_)) _ ⟨?_, (hd s sa hS).2⟩
                · split <;> omega
                · simp only [not_or, Int.not_lt] at hC
                  show sa.minBalance ≤ (↑sa.balance : Int).toNat + (↑sa.supervisorBalance - ↑t : Int).toNat
                  omega

end Spec.Acc
