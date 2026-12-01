import Spec.JamAccumulate.Balance
import Spec.JamAccumulate.Dispatch
import Spec.JamAccumulate.ProvideInv
import Spec.JamCodec
import Spec.JamPvm.PsiMSim
import Spec.JamAccumulate.PsiA
import Spec.JamAccumulate.AccPar
import Spec.JamAccumulate.Accumulation
import Spec.JamAccumulate.Fits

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

theorem depositOK_insert_insert {d : Accounts} (hd : DepositOK d) (k : Nat) (a : ServiceAccount)
    {b : ServiceAccount} (hb : AcctOK b) : DepositOK ((d.insert k a).insert k b) := by
  intro k' a' h
  rw [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_insert] at h
  split at h
  · cases h; exact hb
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
      · simp only [hF, ite_true]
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
      · simp only [hF, ite_false]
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

theorem weight_creditAcct (a : ServiceAccount) (mode amount : Nat) :
    weight a ≤ weight (creditAcct a mode amount) := by
  unfold creditAcct weight; split <;> (simp only []; omega)

theorem acctOK_credit {a : ServiceAccount} (h : AcctOK a) (mode amount : Nat) :
    AcctOK (creditAcct a mode amount) := by
  refine ⟨?_, ?_⟩
  · rw [minBalance_credit]; have := weight_creditAcct a mode amount; unfold weight at this; exact Nat.le_trans h.1 this
  · unfold creditAcct; split <;> exact h.2

/-- A committed transfer keeps `DepositOK`: its CASH test is exactly the source's threshold after the
    debit (and, for $o = 0$ with $s = d$, the credit); the destination's credit only raises it. -/
theorem transferCode_dep (x : Implications) (src dst mode amount l o : Nat) (d' : Accounts)
    (hd : DepositOK x.state.accounts) (h : transferCode x src dst mode amount l o = .ok d') :
    DepositOK d' := by
  rw [transferCode_eq] at h
  split at h
  · rename_i A D hA hD
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · rename_i hcash
            cases h
            have hA' := hd src A hA
            have hdebOK : ∀ cs, weight (srcAfter A mode amount cs) ≥ A.minBalance →
                AcctOK (srcAfter A mode amount cs) := by
              intro cs hw
              refine ⟨?_, ?_⟩
              · unfold srcAfter; split
                · rw [minBalance_credit, minBalance_debit]; unfold srcAfter at hw; simp_all [weight]
                · rw [minBalance_debit]; unfold srcAfter at hw; simp_all [weight]
              · unfold srcAfter creditAcct debitAcct; repeat' split
                all_goals exact hA'.2
            have hw := Nat.le_of_not_lt hcash
            unfold transferAccts
            rw [transferCredit_eq]
            by_cases ho : o ≠ 0
            · simp only [ho, ↓reduceIte, ne_eq, not_false_eq_true]
              have := hdebOK false (by simpa [ho] using hw)
              exact depositOK_insert hd src (by unfold srcAfter at this; simpa using this)
            · have ho' : o = 0 := by omega
              simp only [ho, ↓reduceIte]
              rw [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert]
              by_cases hsd : src = dst
              · subst hsd
                simp only [Std.ReflCmp.compare_self, ↓reduceIte]
                have := hdebOK true (by simpa [ho'] using hw)
                exact depositOK_insert_insert hd src _ (by unfold srcAfter at this; simpa using this)
              · have hne : compare src dst ≠ .eq := fun h => hsd (Std.LawfulEqCmp.eq_of_compare h)
                simp only [hne, ↓reduceIte, ← Std.ExtTreeMap.get?_eq_getElem?, hD]
                have := hdebOK false (by simpa [ho', hsd] using hw)
                exact depositOK_insert (depositOK_insert hd src (by unfold srcAfter at this; simpa using this))
                  dst (acctOK_credit (hd dst D hD) mode amount)
  · cases h

/-! ## Every host call keeps `DepositOK` of $x$ -/

section
variable (env : AccEnv) (gas : Nat) (ω : PVM.Regs) (μ : PVM.Memory) (c : AccCtx) (hd : DepositOK c.1.state.accounts)
include hd

theorem write_dep : DepositOK (write gas ω μ c).ctx.1.state.accounts := by
  rw [write_eq]; unfold charged
  split
  · exact hd
  · dsimp only
    split
    · exact hd
    · exact writeStep_dep c.1 _ _ _ hd

theorem checkpoint_dep : DepositOK (checkpoint gas ω μ c).ctx.1.state.accounts := by
  rw [checkpoint_eq]; unfold charged
  split <;> exact hd

theorem yield_dep : DepositOK (yield gas ω μ c).ctx.1.state.accounts := by
  rw [yield_eq]; unfold charged
  split
  · exact hd
  · dsimp only
    split
    · exact hd
    · exact hd

theorem designate_dep : DepositOK (designate env gas ω μ c).ctx.1.state.accounts := by
  rw [designate_eq]; unfold charged
  split
  · exact hd
  · dsimp only
    split
    · exact hd
    · split <;> exact hd

theorem assign_dep : DepositOK (assign env gas ω μ c).ctx.1.state.accounts := by
  rw [assign_eq]; unfold charged
  split
  · exact hd
  · dsimp only
    split
    · exact hd
    · split
      · exact hd
      · split
        · exact hd
        · split <;> exact hd

theorem bless_dep : DepositOK (bless env gas ω μ c).ctx.1.state.accounts := by
  rw [bless_eq]; unfold charged
  split
  · exact hd
  · dsimp only
    split
    · have hacc : ∀ (x : Implications) C mw vw rw o n as zs,
          (blessStep x C mw vw rw o n as zs).2.state.accounts = x.state.accounts := by
        intro x C mw vw rw o n as zs
        unfold blessStep; dsimp only; repeat' split
        all_goals rfl
      rw [hacc]; exact hd
    · exact hd

theorem eject_dep (hs : (c.1.state.accounts.get? c.1.id).isSome) :
    DepositOK (eject env gas ω μ c).ctx.1.state.accounts := by
  rw [eject_eq]; unfold charged
  split
  · exact hd
  · exact ejectStep_dep c.1 _ _ hd hs

theorem upgrade_dep : DepositOK (upgrade gas ω μ c).ctx.1.state.accounts := by
  rw [upgrade_eq]; unfold charged
  split
  · exact hd
  · cases readMem μ (reg ω 8) 32 with
    | none => exact hd
    | some h => exact upgradeStep_dep c.1 _ h _ _ hd

theorem supervisor_dep : DepositOK (supervisor gas ω μ c).ctx.1.state.accounts := by
  rw [supervisor_eq]; unfold charged
  split
  · exact hd
  · exact supervisorStep_dep c.1 _ _ hd

theorem new_dep : DepositOK (new env gas ω μ c).ctx.1.state.accounts := by
  rw [new_eq]; unfold charged
  split
  · exact hd
  · cases readMem μ (reg ω 10) 60 with
    | none => exact hd
    | some e => exact newStep_dep c.1 env.slot _ _ _ e hd

theorem transfer_dep : DepositOK (transfer env gas ω μ c).ctx.1.state.accounts := by
  rw [transfer_eq]
  dsimp only
  generalize (if reg ω 12 = 0 then some [] else readMem μ (reg ω 12) env.params.memoSize) = mo
  cases mo with
  | none =>
    unfold charged
    by_cases hg : gas < 575 <;> simp only [hg, ↓reduceIte, AccHost.panic] <;> exact hd
  | some memo =>
    dsimp only
    cases hT : transferCode c.1 (tgt (reg ω 7) c.1.id) (tgt (reg ω 8) c.1.id) (reg ω 9) (reg ω 10)
        (reg ω 11) (reg ω 12) with
    | error e =>
      dsimp only; unfold charged
      by_cases hg : gas < 575 <;> simp only [hg, ↓reduceIte, r7] <;> exact hd
    | ok d' =>
      dsimp only; unfold charged
      by_cases hg : gas < 575 + if reg ω 12 = 0 then 0 else reg ω 11
      · simp only [hg, ↓reduceIte]; exact hd
      · simp only [hg, ↓reduceIte, r7, updX]
        exact transferCode_dep c.1 _ _ _ _ _ _ d' hd hT

theorem query_dep : DepositOK (query gas ω μ c).ctx.1.state.accounts := by
  rw [query_eq]; unfold charged
  split
  · exact hd
  · dsimp only
    split
    · exact hd
    · cases readMem μ (reg ω 8) 32 with
      | none => exact hd
      | some h =>
        dsimp only
        cases namedAccount c.1.self c.1.state.accounts (reg ω 7) with
        | none => exact hd
        | some _ => exact hd

theorem solicit_dep : DepositOK (solicit env gas ω μ c).ctx.1.state.accounts := by
  rw [solicit_eq]; unfold charged
  split
  · exact hd
  · dsimp only
    split
    · exact hd
    · cases readMem μ (reg ω 8) 32 with
      | none => exact hd
      | some h => exact solicitStep_dep c.1 _ h _ _ hd

theorem forget_dep : DepositOK (forget env gas ω μ c).ctx.1.state.accounts := by
  rw [forget_eq]; unfold charged
  split
  · exact hd
  · dsimp only
    split
    · exact hd
    · cases readMem μ (reg ω 8) 32 with
      | none => exact hd
      | some h => exact forgetStep_dep c.1 _ h _ _ _ hd

theorem provide_dep : DepositOK (provide gas ω μ c).ctx.1.state.accounts := by
  rw [provide_eq]; unfold charged
  split
  · exact hd
  · dsimp only
    split
    · exact hd
    · cases readMem μ (reg ω 8) (reg ω 9) with
      | none => exact hd
      | some i =>
        have hacc : ∀ (X : Implications) S i z, (provideStep X S i z).2.state.accounts = X.state.accounts := by
          intro X S i z; unfold provideStep; repeat' split
          all_goals rfl
        dsimp only
        rw [hacc]; exact hd

/-- **Every host call keeps `DepositOK` of $x$** (given $x_s$ is an account, for `eject`). -/
theorem dispatch_dep (n : Nat) (hs : (c.1.state.accounts.get? c.1.id).isSome) :
    DepositOK (dispatch env n gas ω μ c).ctx.1.state.accounts := by
  unfold dispatch
  split
  · rw [hostGas_ctx]; exact hd
  · rw [hostGrowHeap_ctx]; exact hd
  · rw [hostFetch_ctx]; exact hd
  · rw [hostLookup_ctx]; exact hd
  · rw [hostRead_ctx]; exact hd
  · exact write_dep gas ω μ c hd
  · rw [hostInfo_ctx]; exact hd
  · exact bless_dep env gas ω μ c hd
  · exact assign_dep env gas ω μ c hd
  · exact designate_dep env gas ω μ c hd
  · exact checkpoint_dep gas ω μ c hd
  · exact new_dep env gas ω μ c hd
  · exact upgrade_dep gas ω μ c hd
  · exact transfer_dep env gas ω μ c hd
  · exact eject_dep env gas ω μ c hd hs
  · exact query_dep gas ω μ c hd
  · exact solicit_dep env gas ω μ c hd
  · exact forget_dep env gas ω μ c hd
  · exact yield_dep gas ω μ c hd
  · exact provide_dep gas ω μ c hd
  · exact supervisor_dep gas ω μ c hd
  · split <;> exact hd

end

/-! ## Ψ_M and Ψ_A -/

/-- The context invariant: both dimensions `DepositOK`, and $x_s$ an account of $x$. -/
def CtxDep (c : AccCtx) : Prop :=
  DepositOK c.1.state.accounts ∧ DepositOK c.2.state.accounts ∧ (c.1.state.accounts.get? c.1.id).isSome

theorem accHostFn_dep (env : AccEnv) : Spec.Pvm.StepSim (accHostFn env) (accHostFn env) id (fun c _ => CtxDep c) := by
  intro n gas ω μ h hh
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hh
  rw [accHostFn_eq]
  dsimp only
  refine ⟨dispatch_dep env gas.toNat ω μ h h1 n h3, ?_, (dispatch_keeps env n gas.toNat ω μ h h3).2.1⟩
  rcases dispatch_y env n gas.toNat ω μ h with e | e <;> rw [e]
  · exact h2
  · exact h1

theorem psiM_dep (env : AccEnv) (b : ByteArray) (i : Nat) (gas : UInt64) (a : ByteArray) (c : AccCtx)
    (hc : CtxDep c) : CtxDep (PVM.psiM b i gas a (accHostFn env) c).2.2 := by
  have := (Spec.Pvm.psiM_sim (accHostFn env) (accHostFn env) id (fun c _ => CtxDep c) (accHostFn_dep env)
    b i gas a c (fun _ _ => hc)).2.2.2 0 (Nat.zero_le _)
  exact this

/-- **Ψ_A keeps `DepositOK`.** -/
theorem psiA_dep (params : Params) (entropy : List UInt8) (e : PartialState) (t s g : Nat)
    (inputs : List AccumulateInput) (hd : DepositOK e.accounts) :
    DepositOK (psiA params entropy e t s g inputs).state.accounts := by
  rw [psiA_eq]
  cases hs : e.accounts.get? s with
  | none => exact hd
  | some a =>
    dsimp only
    have hst : DepositOK (creditedState e s a inputs).accounts := by
      unfold creditedState
      exact depositOK_insert hd s (acctOK_mono (hd s a hs) (Nat.le_refl _) (Nat.le_refl _) rfl
        (by simp only []; omega))
    have hself : ((creditedState e s a inputs).accounts.get? s).isSome := by
      unfold creditedState
      rw [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert_self]; rfl
    rw [psiARun_eq]
    split
    · exact hst
    · split
      · exact hst
      · dsimp only
        generalize hx : initImplications _ _ _ _ _ = x
        have hc : CtxDep (x, x) := by
          rw [← hx, initImplications_eq]; exact ⟨hst, hst, hself⟩
        split
        · exact (psiM_dep _ _ _ _ _ _ hc).2.1
        · exact (psiM_dep _ _ _ _ _ _ hc).2.1
        · split
          · exact (psiM_dep _ _ _ _ _ _ hc).1
          · exact (psiM_dep _ _ _ _ _ _ hc).1

/-! ## Δ₁ and Δ* -/

section
variable (params : Params) (entropy : List UInt8) (slot : Nat)

theorem accOf_dep (e : PartialState) (t : List DeferredTransfer) (r : List WorkReport)
    (f : Std.ExtTreeMap Nat Nat) (hd : DepositOK e.accounts) (s : Nat) :
    DepositOK (accOf params entropy slot e t r f s).state.accounts := by
  unfold accOf
  dsimp only
  rw [discardIfBoth_eq]
  split
  · exact hd
  · rw [oOf_eq]
    split
    · rw [accOne_eq]; exact psiA_dep _ _ _ _ _ _ _ hd
    · exact hd

theorem mem_toList_get {d : Accounts} {p : Nat × ServiceAccount} (hp : p ∈ d.toList) : d.get? p.1 = some p.2 := by
  rw [Std.ExtTreeMap.get?_eq_getElem?]
  exact (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some).mp hp

theorem foldl_insert_dep : ∀ (L : List (Nat × ServiceAccount)) (init : Accounts), DepositOK init →
    (∀ p ∈ L, AcctOK p.2) → DepositOK (L.foldl (fun mm p => mm.insert p.1 p.2) init)
  | [], _, h, _ => h
  | p :: ps, init, h, hl => by
    rw [List.foldl_cons]
    exact foldl_insert_dep ps _ (depositOK_insert h p.1 (hl p List.mem_cons_self))
      (fun q hq => hl q (List.mem_cons_of_mem _ hq))

theorem foldl_insert_map_dep (n : Accounts) (hn : DepositOK n) (init : Accounts) (hi : DepositOK init) :
    DepositOK (n.foldl (fun mm k a => mm.insert k a) init) := by
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList]
  exact foldl_insert_dep _ init hi (fun p hp => hn p.1 p.2 (mem_toList_get hp))

theorem foldl_opt_dep (M : Nat → Option ServiceAccount) (hM : ∀ s a, M s = some a → AcctOK a) :
    ∀ (L : List Nat) (init : Accounts), DepositOK init →
      DepositOK (L.foldl (fun mm s => match M s with | some a => mm.insert s a | none => mm) init)
  | [], _, h => h
  | x :: xs, init, h => by
    rw [List.foldl_cons]
    apply foldl_opt_dep M hM xs
    cases hx : M x with
    | none => exact h
    | some a => exact depositOK_insert h x (hM x a hx)

theorem empty_dep : DepositOK (∅ : Accounts) := by
  intro k a h; simp at h

theorem mOf_dep (e : PartialState) (t : List DeferredTransfer) (r : List WorkReport)
    (f : Std.ExtTreeMap Nat Nat) (hd : DepositOK e.accounts) :
    DepositOK (mOf params entropy slot e t r f) := by
  unfold mOf
  dsimp only
  refine foldl_opt_dep _ ?_ _ _ empty_dep
  intro s a h
  split at h
  · exact accOf_dep params entropy slot e t r f hd s s a h
  · exact accOf_dep params entropy slot e t r f hd _ s a h

theorem collectStep_dep (d n acc n' : Accounts) (hn : DepositOK n) (ha : DepositOK acc)
    (h : collectStep d n acc = .ok n') : DepositOK n' := by
  unfold collectStep at h
  have key : ∀ (L : List (Nat × ServiceAccount)) (m : Accounts), DepositOK m → (∀ p ∈ L, AcctOK p.2) →
      ∀ m', L.foldlM (m := Except AccumulationError) (fun (n' : Accounts) (p : Nat × ServiceAccount) =>
        if d.contains p.1 then Except.ok n'
        else if n.contains p.1 then Except.error (AccumulationError.newServiceConflict p.1)
        else Except.ok (n'.insert p.1 p.2)) m = Except.ok m' → DepositOK m' := by
    intro L
    induction L with
    | nil => intro m hm _ m' h; cases h; exact hm
    | cons p ps ih =>
      intro m hm hl m' h
      rw [List.foldlM_cons] at h
      split at h
      · exact ih m hm (fun q hq => hl q (List.mem_cons_of_mem _ hq)) m' h
      · split at h
        · cases h
        · exact ih _ (depositOK_insert hm p.1 (hl p List.mem_cons_self))
            (fun q hq => hl q (List.mem_cons_of_mem _ hq)) m' h
  exact key _ n hn (fun p hp => ha p.1 p.2 (mem_toList_get hp)) n' h

theorem collectNew_dep (d : Accounts) (outs : List Accounts) (ho : ∀ o ∈ outs, DepositOK o) (n : Accounts)
    (h : collectNew d outs = .ok n) : DepositOK n := by
  rw [collectNew_eq] at h
  have key : ∀ (L : List Accounts) (m : Accounts), DepositOK m → (∀ o ∈ L, DepositOK o) → ∀ m',
      L.foldlM (m := Except AccumulationError) (fun n acc => collectStep d n acc) m = Except.ok m' →
        DepositOK m' := by
    intro L
    induction L with
    | nil => intro m hm _ m' h; cases h; exact hm
    | cons o os ih =>
      intro m hm hl m' h
      rw [List.foldlM_cons] at h
      cases hc : collectStep d m o with
      | error err => rw [hc] at h; cases h
      | ok m2 =>
        rw [hc] at h
        exact ih m2 (collectStep_dep d m o m2 hm (hl o List.mem_cons_self) hc)
          (fun q hq => hl q (List.mem_cons_of_mem _ hq)) m' h
  exact key outs ∅ empty_dep ho n h

theorem provStep_dep (d : Accounts) (hd : DepositOK d) (p : Nat × List UInt8) :
    DepositOK (provStep slot d p) := by
  unfold provStep
  dsimp only
  cases hp : d.get? p.1 with
  | none => exact hd
  | some a =>
    dsimp only
    split
    · rename_i hq
      have hq' : a.requestGet (Blake2b.hash256 ⟨p.2.toArray⟩).toList p.2.length = some [] := by
        simpa using hq
      obtain ⟨e1, e2, e3, e4, e5⟩ := requestSet_some hq' [slot]
      exact depositOK_insert hd p.1 (acctOK_mono (hd p.1 a hp) (Nat.le_of_eq e1) (Nat.le_of_eq e2) e3
        (Nat.le_of_eq (by simp only []; rw [e4, e5])))
    · exact hd

theorem integrateProvisions_dep (d : Accounts) (hd : DepositOK d) (p : Provisions) :
    DepositOK (integrateProvisions slot d p) := by
  rw [integrateProvisions_eq]
  have key : ∀ (L : List (Nat × List UInt8)) (m : Accounts), DepositOK m → DepositOK (L.foldl (provStep slot) m) := by
    intro L
    induction L with
    | nil => intro m hm; exact hm
    | cons q qs ih => intro m hm; rw [List.foldl_cons]; exact ih _ (provStep_dep slot m hm q)
  exact key _ d hd

/-- **Δ* keeps `DepositOK`.** -/
theorem accPar_dep (e : PartialState) (t : List DeferredTransfer) (r : List WorkReport)
    (f : Std.ExtTreeMap Nat Nat) (hd : DepositOK e.accounts) (res : PartialState × List DeferredTransfer ×
      List (Nat × List UInt8) × List (Nat × Nat))
    (h : accPar params entropy slot e t r f = .ok res) : DepositOK res.1.accounts := by
  rw [accPar_eq] at h
  dsimp only at h
  split at h
  · cases h
  · rename_i n hn
    cases h
    show DepositOK (integrateProvisions slot (mergedOf params entropy slot e t r f n) _)
    apply integrateProvisions_dep
    unfold mergedOf
    refine foldl_insert_map_dep n ?_ _ (mOf_dep params entropy slot e t r f hd)
    refine collectNew_dep _ _ ?_ n hn
    intro o ho
    simp only [List.mem_map] at ho
    obtain ⟨s, _, rfl⟩ := ho
    exact accOf_dep params entropy slot e t r f hd s

end

/-! ## Δ+ and the accumulation STF -/

section
variable (params : Params) (entropy : List UInt8) (slot : Nat)

/-- `P` holds of every round's starting state along jam-lean's `accSeq` run (like `SeqFits`). -/
def AllRounds (P : PartialState → Prop) : Nat → Int → List DeferredTransfer → List WorkReport → PartialState →
    Std.ExtTreeMap Nat Nat → Prop
  | 0, _, _, _, _, _ => True
  | fuel + 1, g, t, r, e, f =>
    P e ∧
      (match roundSplit g t r e f with
       | (i, tBang, tQ, n) =>
         n = 0 ∨
           match accPar params entropy slot e tBang (r.take i) f with
           | .ok (eStar, tStar, _, uStar) =>
             AllRounds P fuel (g + ((tStar.map (·.gas)).sum : Nat) - ((uStar.map (·.2)).sum : Nat))
               (tQ ++ tStar) (r.drop i) eStar ∅
           | .error _ => True)

/-- **Every round's state is `DepositOK`** when the first is. -/
theorem allRounds_dep : ∀ (fuel : Nat) (g : Int) (t : List DeferredTransfer) (r : List WorkReport)
    (e : PartialState) (f : Std.ExtTreeMap Nat Nat), DepositOK e.accounts →
    AllRounds params entropy slot (fun e => DepositOK e.accounts) fuel g t r e f
  | 0, _, _, _, _, _, _ => trivial
  | fuel + 1, g, t, r, e, f, hd => by
    refine ⟨hd, ?_⟩
    dsimp only
    by_cases hn : (roundSplit g t r e f).2.2.2 = 0
    · exact Or.inl hn
    · refine Or.inr ?_
      split
      · rename_i eStar tStar b uStar hp
        exact allRounds_dep fuel _ _ _ eStar ∅ (accPar_dep params entropy slot _ _ _ _ hd _ hp)
      · trivial

/-- **Δ+ keeps `DepositOK`.** -/
theorem accSeq_dep : ∀ (fuel : Nat) (g : Int) (t : List DeferredTransfer) (r : List WorkReport)
    (e : PartialState) (f : Std.ExtTreeMap Nat Nat), DepositOK e.accounts →
    ∀ res, accSeq params entropy slot fuel g t r e f = .ok res → DepositOK res.2.1.accounts
  | 0, _, _, _, _, _, _, _, h => by simp [accSeq] at h
  | fuel + 1, g, t, r, e, f, hd, res, h => by
    rw [accSeq_succ_eq] at h
    dsimp only at h
    split at h
    · cases h; exact hd
    · simp only [bind, Except.bind] at h
      cases hp : accPar params entropy slot e (roundSplit g t r e f).2.1
          (r.take (roundSplit g t r e f).1) f with
      | error err => rw [hp] at h; cases h
      | ok x =>
        rw [hp] at h
        obtain ⟨eStar, tStar, bStar, uStar⟩ := x
        dsimp only at h
        cases hs : accSeq params entropy slot fuel _ ((roundSplit g t r e f).2.2.1 ++ tStar)
            (r.drop (roundSplit g t r e f).1) eStar ∅ with
        | error err => rw [hs] at h; cases h
        | ok y =>
          rw [hs] at h
          cases h
          exact accSeq_dep fuel _ _ _ eStar ∅ (accPar_dep params entropy slot _ _ _ _ hd _ hp) y hs

end

/-- **The accumulation STF keeps `DepositOK`**: jam-lean's `accumulate` from a `DepositOK` pre-state
    returns a `DepositOK` post-state (the `lastAcc` updates do not touch the threshold). -/
theorem accumulate_dep (params : Params) (pre : AccState) (slot : Nat) (reports : List WorkReport)
    (hd : DepositOK pre.pstate.accounts) (res : AccResult)
    (h : accumulate params pre slot reports = .ok res) : DepositOK res.state.pstate.accounts := by
  unfold accumulate at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · rename_i x hx
    obtain ⟨n, e', b, u, t⟩ := x
    cases h
    have he' := accSeq_dep params pre.entropy slot _ _ _ _ _ _ hd _ hx
    have key : ∀ (L : List (Nat × Nat × Nat × Nat)) (d : Accounts), DepositOK d →
        DepositOK (L.foldl (fun (d : Accounts) (p : Nat × Nat × Nat × Nat) =>
          match d.get? p.1 with
          | some a => d.insert p.1 { a with lastAcc := slot }
          | none => d) d) := by
      intro L
      induction L with
      | nil => intro d hd; exact hd
      | cons q qs ih =>
        intro d hd
        rw [List.foldl_cons]
        apply ih
        cases hq : d.get? q.1 with
        | none => exact hd
        | some a => exact depositOK_insert hd q.1 (acctOK_mono (hd q.1 a hq) (Nat.le_refl _) (Nat.le_refl _) rfl (Nat.le_refl _))
    exact key _ _ he'

/-! ## `FootprintInv` across the account operations

Every operation keeps `entries.size ≤ items` except `requestErase` on an account with
`entries.size = items`: that needs an entry that contributed only 1 to `items`, i.e. a storage entry
whose 27-octet key collides with a request key (and whose value decodes as a slot list). -/

theorem contains_of_get {m : Std.ExtTreeMap (List UInt8) (List UInt8) compare} {k : List UInt8}
    {v : List UInt8} (h : m.get? k = some v) : m.contains k = true := by
  rw [← Std.ExtTreeMap.isSome_getElem?_eq_contains, ← Std.ExtTreeMap.get?_eq_getElem?, h]; rfl

theorem not_contains_of_get {m : Std.ExtTreeMap (List UInt8) (List UInt8) compare} {k : List UInt8}
    (h : m.get? k = none) : m.contains k = false := by
  rw [← Std.ExtTreeMap.isSome_getElem?_eq_contains, ← Std.ExtTreeMap.get?_eq_getElem?, h]; rfl

theorem storageWrite_footprint (a : ServiceAccount) (k v : List UInt8) (h : a.entries.size ≤ a.items) :
    (a.storageWrite k v).entries.size ≤ (a.storageWrite k v).items := by
  unfold ServiceAccount.storageWrite ServiceAccount.storageGet
  cases hk : a.entries.get? (ServiceAccount.storageKey k) with
  | some old =>
    have hc := contains_of_get hk
    have hpos : 1 ≤ a.entries.size := by
      rcases Nat.eq_zero_or_pos a.entries.size with h0 | h0
      · have he := (Std.ExtTreeMap.eq_empty_iff_size_eq_zero).mpr h0; rw [he] at hc; simp at hc
      · exact h0
    dsimp only
    split
    · simp only [Std.ExtTreeMap.size_erase, hc, ↓reduceIte]; omega
    · simp only [Std.ExtTreeMap.size_insert, hc, ↓reduceIte]; omega
  | none =>
    have hc := not_contains_of_get hk
    dsimp only
    split
    · simp only [Std.ExtTreeMap.size_erase, hc]; simpa using h
    · simp only [Std.ExtTreeMap.size_insert, hc]; simp; omega

theorem requestSet_footprint (a : ServiceAccount) (h' : List UInt8) (z : Nat) (t : List Nat)
    (h : a.entries.size ≤ a.items) : (a.requestSet h' z t).entries.size ≤ (a.requestSet h' z t).items := by
  unfold ServiceAccount.requestSet
  cases hq : a.requestGet h' z with
  | some l =>
    dsimp only
    have hk : (a.entries.get? (ServiceAccount.requestKey h' z)).isSome := by
      unfold ServiceAccount.requestGet at hq
      split at hq
      · cases hg : a.entries.get? (ServiceAccount.requestKey h' z) with
        | none => rw [hg] at hq; cases hq
        | some _ => rfl
      · cases hq
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hk
    simp only [Std.ExtTreeMap.size_insert, contains_of_get hv, ↓reduceIte]; exact h
  | none =>
    dsimp only
    have := Std.ExtTreeMap.size_insert_le (t := a.entries) (k := ServiceAccount.requestKey h' z) (v := ServiceAccount.encodeSlots t)
    omega

/-- `requestErase` keeps `FootprintInv` when the account has fewer entries than items (true whenever
    `items` counts requests twice and no storage key collides with a request key). -/
theorem requestErase_footprint (a : ServiceAccount) (h' : List UInt8) (z : Nat) (h : a.entries.size < a.items) :
    (a.requestErase h' z).entries.size ≤ (a.requestErase h' z).items := by
  unfold ServiceAccount.requestErase
  split
  · rename_i l hq
    dsimp only
    have hk : (a.entries.get? (ServiceAccount.requestKey h' z)).isSome := by
      unfold ServiceAccount.requestGet at hq
      split at hq
      · cases hg : a.entries.get? (ServiceAccount.requestKey h' z) with
        | none => rw [hg] at hq; cases hq
        | some _ => rfl
      · cases hq
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hk
    rw [Std.ExtTreeMap.size_erase, contains_of_get hv]
    simp only [↓reduceIte]
    omega
  · omega

/-! ## Combining per-round facts -/

section
variable (params : Params) (entropy : List UInt8) (slot : Nat)

theorem allRounds_and {P Q : PartialState → Prop} : ∀ (fuel : Nat) (g : Int) (t : List DeferredTransfer)
    (r : List WorkReport) (e : PartialState) (f : Std.ExtTreeMap Nat Nat),
    AllRounds params entropy slot P fuel g t r e f → AllRounds params entropy slot Q fuel g t r e f →
    AllRounds params entropy slot (fun e => P e ∧ Q e) fuel g t r e f
  | 0, _, _, _, _, _, _, _ => trivial
  | fuel + 1, g, t, r, e, f, ⟨hp, hp'⟩, ⟨hq, hq'⟩ => by
    refine ⟨⟨hp, hq⟩, ?_⟩
    dsimp only at hp' hq' ⊢
    rcases hp' with h0 | hp'
    · exact Or.inl h0
    · rcases hq' with h0 | hq'
      · exact Or.inl h0
      · refine Or.inr ?_
        split
        · rename_i eStar tStar b uStar hpar
          rw [hpar] at hp' hq'
          exact allRounds_and fuel _ _ _ eStar ∅ hp' hq'
        · trivial

theorem allRounds_mono {P Q : PartialState → Prop} (hPQ : ∀ e, P e → Q e) : ∀ (fuel : Nat) (g : Int)
    (t : List DeferredTransfer) (r : List WorkReport) (e : PartialState) (f : Std.ExtTreeMap Nat Nat),
    AllRounds params entropy slot P fuel g t r e f → AllRounds params entropy slot Q fuel g t r e f
  | 0, _, _, _, _, _, _ => trivial
  | fuel + 1, g, t, r, e, f, ⟨hp, hp'⟩ => by
    refine ⟨hPQ e hp, ?_⟩
    dsimp only at hp' ⊢
    rcases hp' with h0 | hp'
    · exact Or.inl h0
    · refine Or.inr ?_
      split
      · rename_i eStar tStar b uStar hpar
        rw [hpar] at hp'
        exact allRounds_mono hPQ fuel _ _ _ eStar ∅ hp'
      · trivial

/-- `SeqFits` gives `BalanceBound` at every round's state (the total is at most the supply). -/
theorem allRounds_of_seqFits : ∀ (fuel : Nat) (g : Int) (t : List DeferredTransfer) (r : List WorkReport)
    (e : PartialState) (f : Std.ExtTreeMap Nat Nat), SeqFits params entropy slot fuel g t r e f →
    AllRounds params entropy slot (fun e => BalanceBound e.accounts) fuel g t r e f
  | 0, _, _, _, _, _, _ => trivial
  | fuel + 1, g, t, r, e, f, ⟨hs, hs'⟩ => by
    refine ⟨by unfold BalanceBound; unfold supply at hs; omega, ?_⟩
    dsimp only at hs' ⊢
    rcases hs' with h0 | hs'
    · exact Or.inl h0
    · refine Or.inr ?_
      split
      · rename_i eStar tStar b uStar hpar
        rw [hpar] at hs'
        exact allRounds_of_seqFits fuel _ _ _ eStar ∅ hs'
      · trivial

/-- **The storage-entry cap at every round's state**: from `DepositOK` of the first state (kept, by
    `allRounds_dep`), `FootprintInv` at every round's state (the undischarged `AcctCap` row: it can fail only by a
    `forget` after a storage/request key collision) and `SeqFits` (`BalanceBound` at every round). -/
theorem allRounds_acctCap (fuel : Nat) (g : Int) (t : List DeferredTransfer) (r : List WorkReport)
    (e : PartialState) (f : Std.ExtTreeMap Nat Nat) (hd : DepositOK e.accounts)
    (hfp : AllRounds params entropy slot (fun e => FootprintInv e.accounts) fuel g t r e f)
    (hfits : SeqFits params entropy slot fuel g t r e f) :
    AllRounds params entropy slot
      (fun e => ∀ k a, e.accounts.get? k = some a → a.entries.size + (2 ^ 64 - 1) / 2193 < 2 ^ 64 - 1)
      fuel g t r e f := by
  have h1 := allRounds_and params entropy slot fuel g t r e f (allRounds_dep params entropy slot fuel g t r e f hd) hfp
  have h2 := allRounds_and params entropy slot fuel g t r e f h1 (allRounds_of_seqFits params entropy slot fuel g t r e f hfits)
  exact allRounds_mono params entropy slot (fun e ⟨⟨a, b⟩, c⟩ => acctCap_of e.accounts a b c) fuel g t r e f h2

end

end Spec.Acc
