import Refines.JamAccumulate.Account
import Spec.JamAccumulate.Rest

/-! # `transfer` (Ω_T) proved equal to jam-lean

The source's debit and the destination's credit are `u64` operations; jam-lean's are on `Nat`.
The debit is checked (CASH) before it is made. The credit is a saturating add, which under
`BalanceBound` (the total balance below $2^{64}$, Adam's D2) never saturates: with $s \neq d$ the
source's balance covers the amount, so $d$'s balance plus the amount is at most the two accounts'
weights together (`Spec.Acc.weight_two_le_total`). The two therefore agree exactly. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamAccumulate

open jam_accumulate Bridge Bridge.Pvm Bridge.Acc Bridge.JamCollections Refines.JamCollections Bridge.Account

@[step] theorem LOW_spec : host.general.LOW ⦃ r => r.val = JAM.Result.LOW ⦄ := by
  unfold host.general.LOW
  step* <;> simp_all [core.num.U64.MAX, U64.rMax, U64.numBits, Spec.Acc.LOW_eq, U64.max]

@[step] theorem debits_balance_spec (mode : U64) :
    host.accumulate.debits_balance mode ⦃ b => b = decide (mode.val = 0 ∨ mode.val = 2) ⦄ := by
  unfold host.accumulate.debits_balance
  split
  · rename_i h; simp only [WP.spec_ok]; have : mode.val = 0 := by scalar_tac
    simp [this]
  · rename_i h; simp only [WP.spec_ok]
    have : mode.val ≠ 0 := fun h' => h (by scalar_tac)
    by_cases h2 : mode = 2#u64
    · have : mode.val = 2 := by scalar_tac
      simp_all
    · have : mode.val ≠ 2 := fun h' => h2 (by scalar_tac)
      simp_all

@[step] theorem credits_supervisor_spec (mode : U64) :
    host.accumulate.credits_supervisor mode ⦃ b => b = decide (mode.val = 2 ∨ mode.val = 3) ⦄ := by
  unfold host.accumulate.credits_supervisor
  split
  · rename_i h; simp only [WP.spec_ok]; have : mode.val = 2 := by scalar_tac
    simp [this]
  · rename_i h; simp only [WP.spec_ok]
    have : mode.val ≠ 2 := fun h' => h (by scalar_tac)
    by_cases h2 : mode = 3#u64
    · have : mode.val = 3 := by scalar_tac
      simp_all
    · have : mode.val ≠ 3 := fun h' => h2 (by scalar_tac)
      simp_all

theorem transfer_ps_spec (x : ctx.Implications) (src : U32) (mode : U64) (hx : ImplInv x) :
    host.accumulate.transfer_ps x src mode ⦃ b =>
      b = JAM.AccHost.transferPs (implicationsOf x) src.val mode.val ⦄ := by
  unfold host.accumulate.transfer_ps JAM.AccHost.transferPs
  step as ⟨b, hb⟩
  subst hb
  by_cases hm : mode.val = 0 ∨ mode.val = 2
  · simp only [hm, decide_true, ↓reduceIte]
    exact may_modify_spec x src hx
  · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]
    step with Refines.JamAccount.effective_supervisor_spec x.state.accounts src hx.1.1.1 as ⟨i, hi⟩
    have : (implicationsOf x).id = x.id.val := rfl
    rw [show (implicationsOf x).state.accounts = accountsOf x.state.accounts from rfl, ← hi, this]
    by_cases h : x.id = i
    · subst h; simp
    · have : x.id.val ≠ i.val := fun e => h (UScalar.eq_of_val_eq e)
      simp [h, this]

theorem transfer_pd_spec (x : ctx.Implications) (src dst : U32) (mode o : U64) (hx : ImplInv x) :
    host.accumulate.transfer_pd x src dst mode o ⦃ b =>
      b = JAM.AccHost.transferPd (implicationsOf x) src.val dst.val mode.val o.val ⦄ := by
  unfold host.accumulate.transfer_pd JAM.AccHost.transferPd
  split
  · rename_i h
    have : o.val ≠ 0 := by
      intro h'; have : o = 0#u64 := UScalar.eq_of_val_eq (by simpa using h')
      subst this; simp at h
    simp [this]
  · rename_i h
    have ho : o.val = 0 := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h; rw [h]; rfl
    step with may_modify_spec x dst hx as ⟨b, hb⟩
    rw [← hb]
    simp only [ho, ne_eq, not_true_eq_false, decide_false, Bool.false_or]
    split
    · rename_i hbt
      simp only [hbt, Bool.true_and]
      split
      · rename_i h1; have : mode.val = 1 := by scalar_tac
        simp [this]
      · rename_i h1
        split
        · rename_i h2; have : mode.val = 2 := by scalar_tac
          simp [this]
        · rename_i h2
          have : mode.val ≠ 1 := fun e => h1 (by scalar_tac)
          have : mode.val ≠ 2 := fun e => h2 (by scalar_tac)
          simp only [WP.spec_ok]
          simp_all [bne_iff_ne]
          by_cases e : src = dst
          · subst e; simp
          · have : src.val ≠ dst.val := fun h => e (UScalar.eq_of_val_eq h)
            simp [e, this]
    · rename_i hbf
      have : b = false := by simpa using hbf
      simp [this]

/-- The CASH test on the source's balances, in `Nat`: no saturation occurs while the source's two
    balances sum below $2^{64}$. -/
theorem transfer_cash_spec (sb ssb : U64) (smin : U128) (mode amount : U64) (cs : Bool)
    (hw : sb.val + ssb.val < 2 ^ 64) (A : JAM.ServiceAccount) (hA1 : A.balance = sb.val)
    (hA2 : A.supervisorBalance = ssb.val) (hmin : smin.val = A.minBalance) :
    host.accumulate.transfer_cash sb ssb smin mode amount cs ⦃ b =>
      b = (!Spec.Acc.debitOk A mode.val amount.val ||
        decide (Spec.Acc.weight (Spec.Acc.srcAfter A mode.val amount.val cs) < A.minBalance)) ⦄ := by
  unfold host.accumulate.transfer_cash
  have hdb : ∀ (a : JAM.ServiceAccount) (m n : Nat), (Spec.Acc.debitAcct a m n).minBalance = a.minBalance :=
    Spec.Acc.minBalance_debit
  step as ⟨b, hb⟩
  subst hb
  by_cases hm : mode.val = 0 ∨ mode.val = 2
  · simp only [hm, decide_true, ↓reduceIte]
    have hd : Spec.Acc.debitOk A mode.val amount.val = decide (amount.val ≤ sb.val) := by
      simp [Spec.Acc.debitOk, hm, hA1]
    split
    · rename_i hgt
      have : ¬ amount.val ≤ sb.val := by scalar_tac
      simp [hd, this]
    · rename_i hle
      have hle' : amount.val ≤ sb.val := by scalar_tac
      step as ⟨b1, hb1⟩
      have hdeb : Spec.Acc.debitAcct A mode.val amount.val = { A with balance := A.balance - amount.val } := by
        simp [Spec.Acc.debitAcct, hm]
      cases cs with
      | true =>
        simp only [↓reduceIte]
        step as ⟨b3, hb3⟩
        subst hb3
        by_cases hc : mode.val = 2 ∨ mode.val = 3
        · simp only [hc, decide_true, ↓reduceIte, lift]
          have hs := sat_add_val ssb amount (by omega)
          step*
          simp only [hd, hle', decide_true, Bool.not_true, Bool.false_or, Spec.Acc.srcAfter, ↓reduceIte,
            Spec.Acc.creditAcct, hc, hdeb, Spec.Acc.weight, hA1, hA2]
          simp_all [UScalar.cast_val_eq, UScalarTy.numBits]
          omega
        · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, lift]
          have hs := sat_add_val b1 amount (by omega)
          step*
          simp only [hd, hle', decide_true, Bool.not_true, Bool.false_or, Spec.Acc.srcAfter, ↓reduceIte,
            Spec.Acc.creditAcct, hc, hdeb, Spec.Acc.weight, hA1, hA2]
          simp_all [UScalar.cast_val_eq, UScalarTy.numBits]
          omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        step*
        simp only [hd, hle', decide_true, Bool.not_true, Bool.false_or, Spec.Acc.srcAfter,
          Bool.false_eq_true, ↓reduceIte, hdeb, Spec.Acc.weight, hA1, hA2]
        simp_all [UScalar.cast_val_eq, UScalarTy.numBits]
        omega
  · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hd : Spec.Acc.debitOk A mode.val amount.val = decide (amount.val ≤ ssb.val) := by
      simp [Spec.Acc.debitOk, hm, hA2]
    split
    · rename_i hgt
      have : ¬ amount.val ≤ ssb.val := by scalar_tac
      simp [hd, this]
    · rename_i hle
      have hle' : amount.val ≤ ssb.val := by scalar_tac
      step as ⟨b1, hb1⟩
      have hdeb : Spec.Acc.debitAcct A mode.val amount.val =
          { A with supervisorBalance := A.supervisorBalance - amount.val } := by
        simp [Spec.Acc.debitAcct, hm]
      cases cs with
      | true =>
        simp only [↓reduceIte]
        step as ⟨b3, hb3⟩
        subst hb3
        by_cases hc : mode.val = 2 ∨ mode.val = 3
        · simp only [hc, decide_true, ↓reduceIte, lift]
          have hs := sat_add_val b1 amount (by omega)
          step*
          simp only [hd, hle', decide_true, Bool.not_true, Bool.false_or, Spec.Acc.srcAfter, ↓reduceIte,
            Spec.Acc.creditAcct, hc, hdeb, Spec.Acc.weight, hA1, hA2]
          simp_all [UScalar.cast_val_eq, UScalarTy.numBits]
          omega
        · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, lift]
          have hs := sat_add_val sb amount (by omega)
          step*
          simp only [hd, hle', decide_true, Bool.not_true, Bool.false_or, Spec.Acc.srcAfter, ↓reduceIte,
            Spec.Acc.creditAcct, hc, hdeb, Spec.Acc.weight, hA1, hA2]
          simp_all [UScalar.cast_val_eq, UScalarTy.numBits]
          omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        step*
        simp only [hd, hle', decide_true, Bool.not_true, Bool.false_or, Spec.Acc.srcAfter,
          Bool.false_eq_true, ↓reduceIte, hdeb, Spec.Acc.weight, hA1, hA2]
        simp_all [UScalar.cast_val_eq, UScalarTy.numBits]
        omega

theorem ite_low (o l m : U64) :
    (if o != 0#u64 then ok (decide (l < m)) else ok false : Result Bool) =
      ok (decide (o.val ≠ 0) && decide (l.val < m.val)) := by
  by_cases ho : o = 0#u64
  · subst ho; simp
  · have : o.val ≠ 0 := fun h => ho (UScalar.eq_of_val_eq (by simpa using h))
    simp only [bne_iff_ne, ne_eq, ho, not_false_eq_true, ↓reduceIte, this, decide_true, Bool.true_and]
    rfl

theorem ite_self (o : U64) (a b : U32) :
    (if o = 0#u64 then ok (decide (a = b)) else ok false : Result Bool) =
      ok (decide (o.val = 0) && decide (a.val = b.val)) := by
  by_cases ho : o = 0#u64
  · subst ho
    by_cases e : a = b
    · subst e; simp
    · have : a.val ≠ b.val := fun h => e (UScalar.eq_of_val_eq h)
      simp [e, this]
  · have : o.val ≠ 0 := fun h => ho (UScalar.eq_of_val_eq (by simpa using h))
    simp [ho, this]

/-- The result code of a transfer outcome: the error, or OK. -/
def xferCode : Except Nat JAM.Accounts → Nat
  | .error e => e
  | .ok _ => JAM.Result.OK

/-- `transfer`'s checks: the code of jam-lean's `transferCode`. -/
theorem transfer_check_spec (x : ctx.Implications) (src dst mode amount l o : U64) (hx : ImplInv x)
    (hbal : Spec.Acc.BalanceBound (implicationsOf x).state.accounts) :
    host.accumulate.transfer_check x src dst mode amount l o ⦃ r =>
      r.val = xferCode (JAM.AccHost.transferCode (implicationsOf x) src.val dst.val mode.val amount.val
        l.val o.val) ⦄ := by
  unfold host.accumulate.transfer_check
  rw [Spec.Acc.transferCode_eq]
  have hacc : (implicationsOf x).state.accounts = accountsOf x.state.accounts := rfl
  step as ⟨i, hi⟩
  have hiv : i.val = 2 ^ 32 - 1 := by
    rw [hi, UScalar.cast_val_eq]; simp [core.num.U32.MAX, U32.rMax, U32.numBits]
  split
  · rename_i hgt
    have hD : 2 ^ 32 ≤ src.val := by scalar_tac
    rw [hacc, accounts_get_large _ _ hD]
    step*
    simp [xferCode, Spec.Acc.WHO_eq, host.general.WHO, core.num.U64.MAX] at *; scalar_tac
  · rename_i hle
    step as ⟨i1, hi1⟩
    split
    · rename_i hgt
      have hD : 2 ^ 32 ≤ dst.val := by scalar_tac
      rw [hacc, accounts_get_large _ _ hD]
      step*
      cases (accountsOf x.state.accounts).get? src.val <;>
        simp [xferCode, Spec.Acc.WHO_eq, host.general.WHO, core.num.U64.MAX] at * <;> scalar_tac
    · rename_i hle2
      step as ⟨s1, hs1⟩
      step as ⟨d1, hd1⟩
      have hs1v : s1.val = src.val := by
        rw [hs1, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; scalar_tac)
      have hd1v : d1.val = dst.val := by
        rw [hd1, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; scalar_tac)
      step with accounts_get_spec x s1 hx as ⟨os, hos⟩
      rw [hs1v] at hos
      rw [← hos]
      cases os with
      | none => step*; simp [xferCode, Spec.Acc.WHO_eq, host.general.WHO, core.num.U64.MAX] at *; scalar_tac
      | some sa =>
        simp only [Option.map_some]
        step with Refines.JamAccount.min_balance_spec sa as ⟨smin, hsmin⟩
        step with accounts_get_spec x d1 hx as ⟨od, hod⟩
        rw [hd1v] at hod
        rw [← hod]
        cases od with
        | none => step*; simp [xferCode, Spec.Acc.WHO_eq, host.general.WHO, core.num.U64.MAX] at *; scalar_tac
        | some da =>
          simp only [Option.map_some]
          have hsa : (implicationsOf x).state.accounts.get? src.val = some (accountOf sa) := by
            rw [← hos]; rfl
          have hw := Spec.Acc.weight_le_total _ _ _ hsa
          unfold Spec.Acc.BalanceBound at hbal
          simp only [Spec.Acc.weight, accountOf] at hw
          split
          · rename_i hm
            have : mode.val > 3 := by scalar_tac
            simp only [this, decide_true, Bool.true_or, ↓reduceIte]
            step*; simp [xferCode, Spec.Acc.HUH_eq, host.general.HUH, core.num.U64.MAX] at *; scalar_tac
          · rename_i hm
            have hm' : ¬ mode.val > 3 := by scalar_tac
            simp only [hm', decide_false, Bool.false_or]
            step with transfer_ps_spec x s1 mode hx as ⟨bp, hbp⟩
            rw [hs1v] at hbp
            rw [← hbp]
            split
            · rename_i hbt
              simp only [hbt, Bool.not_true, Bool.false_or]
              step with transfer_pd_spec x s1 d1 mode o hx as ⟨bd, hbd⟩
              rw [hs1v, hd1v] at hbd
              rw [← hbd]
              split
              · rename_i hbdt
                simp only [hbdt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                rw [ite_low]
                have hmm : (accountOf da).minMemoGas = da.min_memo_gas.val := rfl
                rw [hmm]
                by_cases hlow : (decide (o.val ≠ 0) && decide (l.val < da.min_memo_gas.val)) = true
                · rw [hlow]
                  simp only [↓reduceIte]
                  step*; simp_all [xferCode]
                · have hlf : (decide (o.val ≠ 0) && decide (l.val < da.min_memo_gas.val)) = false := by
                    simpa using hlow
                  rw [hlf]
                  rw [ite_self, hs1v, hd1v]
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  refine WP.spec_bind (Pₘ := fun y => y = false) (by simp [WP.spec_ok]) ?_
                  rintro _ rfl
                  rw [if_neg Bool.false_ne_true]
                  refine WP.spec_bind (Pₘ := fun y => y = (decide (o.val = 0) && decide (src.val = dst.val)))
                    (by simp [WP.spec_ok]) ?_
                  rintro _ rfl
                  step with transfer_cash_spec sa.balance sa.supervisor_balance smin mode amount
                    (decide (o.val = 0) && decide (src.val = dst.val))
                    (by omega) (accountOf sa) rfl rfl hsmin as ⟨bc, hbc⟩
                  rw [hbc]
                  by_cases hdo : Spec.Acc.debitOk (accountOf sa) mode.val amount.val = true
                  · simp only [hdo, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
                    by_cases hw2 : Spec.Acc.weight (Spec.Acc.srcAfter (accountOf sa) mode.val amount.val
                        (decide (o.val = 0) && decide (src.val = dst.val))) < (accountOf sa).minBalance
                    · simp only [hw2, decide_true, ↓reduceIte]
                      step*; simp [xferCode, Spec.Acc.CASH_eq, host.general.CASH, core.num.U64.MAX] at *; scalar_tac
                    · simp only [hw2, decide_false, Bool.false_eq_true, ↓reduceIte]
                      step*; simp [xferCode, Spec.Acc.OK_eq, host.general.OK] at *
                  · simp only [Bool.not_eq_true] at hdo
                    simp only [hdo, Bool.not_false, Bool.true_or, ↓reduceIte]
                    step*; simp [xferCode, Spec.Acc.CASH_eq, host.general.CASH, core.num.U64.MAX] at *; scalar_tac
              · rename_i hbdf
                have : bd = false := by simpa using hbdf
                simp only [this, Bool.not_false, ↓reduceIte]
                step*; simp [xferCode, Spec.Acc.HUH_eq, host.general.HUH, core.num.U64.MAX] at *; scalar_tac
            · rename_i hbf
              have : bp = false := by simpa using hbf
              simp only [this, Bool.not_false, Bool.true_or, ↓reduceIte]
              step*; simp [xferCode, Spec.Acc.HUH_eq, host.general.HUH, core.num.U64.MAX] at *; scalar_tac

theorem debit_spec (a : jam_account.ServiceAccount) (mode amount : U64)
    (hok : Spec.Acc.debitOk (accountOf a) mode.val amount.val = true) :
    host.accumulate.debit a mode amount ⦃ r =>
      accountOf r = Spec.Acc.debitAcct (accountOf a) mode.val amount.val ∧ (AcctInv r ↔ AcctInv a) ⦄ := by
  unfold host.accumulate.debit
  step as ⟨b, hb⟩
  subst hb
  unfold Spec.Acc.debitOk at hok
  unfold Spec.Acc.debitAcct
  by_cases hm : mode.val = 0 ∨ mode.val = 2
  · simp only [hm, decide_true, ↓reduceIte] at hok ⊢
    simp only [accountOf, decide_eq_true_eq] at hok
    step*
    simp_all [accountOf, AcctInv]
  · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    simp only [accountOf, decide_eq_true_eq] at hok
    step*
    simp_all [accountOf, AcctInv]

theorem credit_spec (a : jam_account.ServiceAccount) (mode amount : U64)
    (hw : a.balance.val + a.supervisor_balance.val + amount.val < 2 ^ 64) :
    host.accumulate.credit a mode amount ⦃ r =>
      accountOf r = Spec.Acc.creditAcct (accountOf a) mode.val amount.val ∧ (AcctInv r ↔ AcctInv a) ⦄ := by
  unfold host.accumulate.credit
  step as ⟨b, hb⟩
  subst hb
  unfold Spec.Acc.creditAcct
  by_cases hm : mode.val = 2 ∨ mode.val = 3
  · simp only [hm, decide_true, ↓reduceIte, lift]
    have := sat_add_val a.supervisor_balance amount (by omega)
    simp_all [accountOf, AcctInv]
  · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, lift]
    have := sat_add_val a.balance amount (by omega)
    simp_all [accountOf, AcctInv]

/-- The deferred transfers a committed `transfer` appends (none for $o = 0$). -/
def xferNew (src dst mode amount l o : Nat) (memo : ByteArray) : List JAM.DeferredTransfer :=
  if o = 0 then [] else
    [{ source := src, dest := dst, destSupervisor := decide (mode = 2 ∨ mode = 3), amount, memo, gas := l }]

/-- The services a committed `transfer` marks modified. -/
def xferMod (src dst o : Nat) : List Nat := if o = 0 then [src, dst] else [src]

theorem accounts_get_eq (x : ctx.Implications) (k : Nat) :
    (implicationsOf x).state.accounts.get? k = (sortedMap u32Nat accountOf x.state.accounts)[k]? := by
  simp [implicationsOf, partialStateOf, accountsOf, Std.ExtTreeMap.get?_eq_getElem?]

/-- `transfer`'s commit once the checks passed: the bridged result is jam-lean's committed context. -/
theorem transfer_commit_spec (x : ctx.Implications) (src dst : U32) (mode amount l o : U64)
    (memo : alloc.vec.Vec U8) (hx : ImplInv x)
    (hbal : Spec.Acc.BalanceBound (implicationsOf x).state.accounts) (h64 : 2 ^ 32 < Usize.max)
    (hxf : x.xfers.val.length < Usize.max) (A D : JAM.ServiceAccount)
    (hA : (implicationsOf x).state.accounts.get? src.val = some A)
    (hD : (implicationsOf x).state.accounts.get? dst.val = some D)
    (hok : Spec.Acc.debitOk A mode.val amount.val = true) :
    host.accumulate.transfer_commit x src dst mode amount l o memo ⦃ r =>
      implicationsOf r = { implicationsOf x with
        state := { (implicationsOf x).state with
          accounts := Spec.Acc.transferAccts (implicationsOf x).state.accounts src.val dst.val mode.val
            amount.val o.val A },
        xfers := (implicationsOf x).xfers ++ xferNew src.val dst.val mode.val amount.val l.val o.val (vblob memo),
        modified := (xferMod src.val dst.val o.val).foldl (fun s i => s.insert i) (implicationsOf x).modified } ∧
      ImplInv r ⦄ := by
  unfold host.accumulate.transfer_commit
  unfold Spec.Acc.BalanceBound at hbal
  step with sortedMap_get_mut_spec _ u32Nat accountOf u32_keyRefines x.state.accounts src hx.1.1.1
    as ⟨o1, back, hg1, hg2, hg3, hg4⟩
  rw [accounts_get_eq] at hA hD
  simp only [u32Nat] at hg1
  cases o1 with
  | none => simp only [Option.map_none] at hg1; rw [← hg1] at hA; simp at hA
  | some sa =>
    have hsa : accountOf sa = A := by
      simp only [Option.map_some] at hg1; rw [← hg1] at hA; simpa using hA
    obtain ⟨e0, he0, he0v⟩ := hg2 sa rfl
    have hsai : AcctInv sa := he0v ▸ hx.1.1.2 e0 he0
    dsimp only
    step with debit_spec sa mode amount (hsa ▸ hok) as ⟨sa1, hsa1, hsa1i⟩
    obtain ⟨hmap1, hminv1, hmem1⟩ := hg3 sa1 rfl
    rw [hsa] at hsa1
    have hwA := Spec.Acc.weight_le_total _ _ _ (by rw [accounts_get_eq]; exact hA)
    have hwd := Spec.Acc.weight_debit A mode.val amount.val hok
    have hinv1 : ∀ e ∈ (back (some sa1)).val, AcctInv e.value := by
      intro e he
      rcases hmem1 e he with h | h
      · exact hx.1.1.2 e h
      · rw [h]; exact hsa1i.mpr hsai
    split
    · rename_i ho0
      have ho : o.val = 0 := by rw [ho0]; rfl
      step with sortedMap_get_mut_spec _ u32Nat accountOf u32_keyRefines (back (some sa1)) dst hminv1
        as ⟨o2, back2, h21, h22, h23, h24⟩
      rw [hmap1] at h21
      have hd1 : ((sortedMap u32Nat accountOf x.state.accounts).insert (u32Nat src) (accountOf sa1))[u32Nat dst]? =
          some (if src.val = dst.val then Spec.Acc.debitAcct A mode.val amount.val else D) := by
        rw [Std.ExtTreeMap.getElem?_insert]
        by_cases e : src.val = dst.val
        · have : compare (u32Nat src) (u32Nat dst) = .eq := by simp [u32Nat, e]
          simp [this, e, hsa1]
        · have : ¬ compare (u32Nat src) (u32Nat dst) = .eq := by simp [u32Nat, e]
          simp only [this, ↓reduceIte, e]; exact hD
      rw [hd1] at h21
      cases o2 with
      | none => simp at h21
      | some da =>
        have hda : accountOf da = if src.val = dst.val then Spec.Acc.debitAcct A mode.val amount.val else D := by
          simpa using h21
        obtain ⟨e1, he1, he1v⟩ := h22 da rfl
        have hdai : AcctInv da := by
          rcases hmem1 e1 he1 with h | h
          · exact he1v ▸ hx.1.1.2 e1 h
          · rw [← he1v, h]; exact hsa1i.mpr hsai
        have hw : da.balance.val + da.supervisor_balance.val + amount.val < 2 ^ 64 := by
          have : da.balance.val + da.supervisor_balance.val = Spec.Acc.weight (accountOf da) := rfl
          rw [this, hda]
          split
          · omega
          · rename_i e
            have := Spec.Acc.weight_two_le_total _ _ _ _ _ e (by rw [accounts_get_eq]; exact hA)
              (by rw [accounts_get_eq]; exact hD)
            omega
        dsimp only
        step with credit_spec da mode amount hw as ⟨da1, hda1, hda1i⟩
        obtain ⟨hmap2, hminv2, hmem2⟩ := h23 da1 rfl
        step with sortedSet_insert_spec _ u32Nat u32_keyRefines x.modified src hx.2.2 (modified_cap x hx h64)
          as ⟨ss, hss, hssi⟩
        step with sortedSet_insert_spec _ u32Nat u32_keyRefines ss dst hssi
          (Nat.lt_of_le_of_lt (sortedSet_u32_length ss hssi) h64) as ⟨ss1, hss1, hss1i⟩
        refine ⟨?_, ⟨⟨hminv2, ?_⟩, hx.1.2⟩, hx.2.1, hss1i⟩
        · simp only [implicationsOf, partialStateOf, accountsOf, hmap2, hmap1, hss1, hss, xferNew, xferMod, ho,
            ↓reduceIte, List.append_nil, List.foldl_cons, List.foldl_nil]
          unfold Spec.Acc.transferAccts
          rw [Spec.Acc.transferCredit_eq]
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, ho]
          rw [Std.ExtTreeMap.get?_eq_getElem?]
          have hd2 := hd1
          rw [hsa1] at hd2
          simp only [u32Nat] at hd2
          rw [hd2, hda1, hda, hsa1]
          rfl
        · intro e he
          rcases hmem2 e he with h | h
          · exact hinv1 e h
          · rw [h]; exact hda1i.mpr hdai
    · rename_i ho0
      have ho : o.val ≠ 0 := fun h => ho0 (UScalar.eq_of_val_eq (by simpa using h))
      step as ⟨b, hb⟩
      step with alloc.vec.Vec.push_spec x.xfers _ hxf as ⟨v, hv⟩
      step with sortedSet_insert_spec _ u32Nat u32_keyRefines x.modified src hx.2.2 (modified_cap x hx h64)
        as ⟨ss, hss, hssi⟩
      refine ⟨?_, ⟨⟨hminv1, hinv1⟩, hx.1.2⟩, hx.2.1, hssi⟩
      simp only [implicationsOf, partialStateOf, accountsOf, hmap1, hss, xferNew, xferMod, ho, ↓reduceIte,
        List.foldl_cons, List.foldl_nil, hv, List.map_append, List.map_cons, List.map_nil]
      unfold Spec.Acc.transferAccts
      rw [Spec.Acc.transferCredit_eq]
      simp only [ne_eq, ho, not_false_eq_true, ↓reduceIte, hsa1, hb]
      rfl

/-- The memo read: none for $o = 0$, otherwise the $\mathsf{W}_T$ octets at $o$. -/
theorem memo_spec {M : Type} (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop) (hok : MemOK inst R)
    (m : M) (μ : PVM.Memory) (hR : R m μ) (o : U64) (params : jam_work.Params) (h64 : 2 ^ 32 < Usize.max) :
    (if o = 0#u64 then ok (some (alloc.vec.Vec.new U8))
     else do
       let i2 ← lift (UScalar.cast .U64 params.memo_size)
       host.general.read_mem inst m o i2) ⦃ mo =>
      mo.map bytes = if o.val = 0 then some [] else JAM.AccHost.readMem μ o.val params.memo_size.val ⦄ := by
  split
  · rename_i ho
    have : o.val = 0 := by rw [ho]; rfl
    simp [this, bytes, alloc.vec.Vec.new]
  · rename_i ho
    have : o.val ≠ 0 := fun h => ho (UScalar.eq_of_val_eq (by simpa using h))
    simp only [this, ↓reduceIte, lift]
    have hc : (UScalar.cast .U64 params.memo_size).val = params.memo_size.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have := params.memo_size.hBounds; simp [UScalarTy.numBits] at *; omega)
    have := read_mem_spec inst R hok m μ hR o (UScalar.cast .U64 params.memo_size) h64
    rw [hc] at this
    refine WP.spec_bind (Pₘ := fun y => y = UScalar.cast .U64 params.memo_size) (by simp [WP.spec_ok]) ?_
    rintro _ rfl; exact this

/-- `transfer` (Ω_T) on the context. Under `BalanceBound` the credit never saturates, so the Rust
    agrees with jam-lean exactly; the result keeps `BalanceBound`. `hxf` is the capacity of the
    deferred-transfer vector. -/
theorem host_transfer_spec {M : Type} (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop)
    (hok : MemOK inst R) (gas : U64) (regs : Std.Array U64 13#usize) (m : M) (μ : PVM.Memory)
    (hR : R m μ) (params : jam_work.Params) (env : JAM.AccEnv)
    (henv : env.params = Bridge.Work.paramsOf params) (c : ctx.AccCtx) (hc : CtxInv c)
    (hbal : Spec.Acc.BalanceBound (ctxOf c).1.state.accounts)
    (hxf : c.x.xfers.val.length < Usize.max) (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.host_transfer inst gas regs m params c ⦃ r =>
      AgreesAcc R r (JAM.AccHost.transfer env gas.val (regsOf regs) μ (ctxOf c)) ∧ CtxInv r.2.2.2 ∧
      Spec.Acc.BalanceBound (ctxOf r.2.2.2).1.state.accounts ⦄ := by
  unfold host.accumulate.host_transfer
  rw [Spec.Acc.transfer_eq]
  have hms : env.params.memoSize = params.memo_size.val := by rw [henv]; rfl
  rw [hms]
  step as ⟨mode, hmode⟩
  step as ⟨amount, hamount⟩
  step as ⟨l, hl⟩
  step as ⟨o, ho⟩
  step as ⟨w7, hw7⟩
  step with tgt_spec w7 c.x.id as ⟨src, hsrc⟩
  step as ⟨w8, hw8⟩
  step with tgt_spec w8 c.x.id as ⟨dst, hdst⟩
  have hid : (ctxOf c).1.id = c.x.id.val := rfl
  rw [reg7, reg8, reg9, reg10, reg11, reg12, ← hmode, ← hamount, ← hl, ← ho, ← hw7, ← hw8, hid, ← hsrc, ← hdst]
  step with memo_spec inst R hok m μ hR o params h64 as ⟨mo, hmo⟩
  cases mo with
  | none =>
    rw [← hmo]
    step with charge_spec gas (some 575#u64) 575 (by simp [GasIs]) as ⟨cg, hcg⟩
    rw [charged_of_charge hcg]
    cases cg with
    | none => simp [AgreesAcc, hostStatusOf, hR, hc, hbal]
    | some left => simp [AgreesAcc, hostStatusOf, hR, hc, hbal, Spec.Acc.panic_eq]
  | some memo =>
    rw [← hmo]
    simp only [Option.map_some]
    step with transfer_check_spec c.x src dst mode amount l o hc.1 hbal as ⟨r, hr⟩
    cases hT : JAM.AccHost.transferCode (ctxOf c).1 src.val dst.val mode.val amount.val l.val o.val with
    | error e =>
      have hT' : JAM.AccHost.transferCode (implicationsOf c.x) src.val dst.val mode.val amount.val l.val
          o.val = .error e := hT
      rw [hT', xferCode] at hr
      have hne : r ≠ host.general.OK := by
        intro h; rw [h] at hr
        exact Spec.Acc.transferCode_err_ne _ _ _ _ _ _ _ e hT' (by simp [host.general.OK] at hr; omega)
      simp only [hne, ↓reduceIte]
      step with add_gas_spec 575#u64 (some 0#u64) 0 (by simp [GasIs]) as ⟨g1, hg1⟩
      step with charge_spec gas g1 575 (by simpa using hg1) as ⟨cg, hcg⟩
      rw [charged_of_charge hcg]
      cases cg with
      | none => simp [AgreesAcc, hostStatusOf, hR, hc, hbal]
      | some left =>
        simp only [↓reduceIte]
        step as ⟨regs1, hregs1⟩
        simp only [WP.spec_ok, AgreesAcc, hostStatusOf, true_and, Spec.Acc.r7_eq]
        refine ⟨⟨by rw [hregs1, regsOf_set7, hr], hR, by simp⟩, hc, hbal⟩
    | ok d' =>
      have hT' : JAM.AccHost.transferCode (implicationsOf c.x) src.val dst.val mode.val amount.val l.val
          o.val = .ok d' := hT
      rw [hT', xferCode] at hr
      have hrok : r = host.general.OK := UScalar.eq_of_val_eq (by rw [hr]; simp [host.general.OK, Spec.Acc.OK_eq])
      obtain ⟨A, D, hA, hD, hdo, hd'⟩ := Spec.Acc.transferCode_ok _ _ _ _ _ _ _ _ hT'
      simp only [hrok, ↓reduceIte]
      have ht : (if o.val = 0 then 0 else l.val) =
          (if o != 0#u64 then l else 0#u64 : U64).val := by
        by_cases h0 : o = 0#u64
        · subst h0; simp
        · have : o.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by simpa using h))
          simp [h0, this]
      have hite : (if o != 0#u64 then ok l else ok 0#u64 : Result U64) =
          ok (if o != 0#u64 then l else 0#u64) := by split <;> rfl
      rw [hite]
      step with add_gas_spec 575#u64 (some (if o != 0#u64 then l else 0#u64))
        (if o != 0#u64 then l else 0#u64 : U64).val (by simp [GasIs]) as ⟨g1, hg1⟩
      step with charge_spec gas g1 (575#u64.val + (if o != 0#u64 then l else 0#u64 : U64).val) hg1 as ⟨cg, hcg⟩
      rw [← ht] at hcg
      rw [charged_of_charge hcg]
      cases cg with
      | none => simp [AgreesAcc, hostStatusOf, hR, hc, hbal]
      | some left =>
        simp only [↓reduceIte]
        have hsl : src.val < 2 ^ 32 := by
          by_contra hh
          rw [show (implicationsOf c.x).state.accounts = accountsOf c.x.state.accounts from rfl,
            accounts_get_large _ _ (by omega)] at hA
          simp at hA
        have hdl : dst.val < 2 ^ 32 := by
          by_contra hh
          rw [show (implicationsOf c.x).state.accounts = accountsOf c.x.state.accounts from rfl,
            accounts_get_large _ _ (by omega)] at hD
          simp at hD
        step as ⟨s1, hs1⟩
        step as ⟨d1, hd1⟩
        have hs1v : s1.val = src.val := by
          rw [hs1, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
        have hd1v : d1.val = dst.val := by
          rw [hd1, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
        rw [← hs1v] at hA; rw [← hd1v] at hD
        step with transfer_commit_spec c.x s1 d1 mode amount l o memo hc.1 hbal h64 hxf A D hA hD hdo
          as ⟨x', hx'1, hx'2⟩
        step as ⟨regs1, hregs1⟩
        simp only [WP.spec_ok, AgreesAcc, hostStatusOf, true_and, Spec.Acc.r7_eq, Spec.Acc.updX_eq]
        have hctx : ctxOf { c with x := x' } = (implicationsOf x', (ctxOf c).2) := rfl
        refine ⟨⟨by rw [hregs1, regsOf_set7]; simp [host.general.OK, Spec.Acc.OK_eq], hR, ?_⟩, ⟨hx'2, hc.2⟩, ?_⟩
        · rw [hctx, hx'1, hd', hs1v, hd1v]
          simp only [xferNew, xferMod]
          by_cases h0 : o.val = 0
          · simp [h0, ctxOf]; rfl
          · simp [h0, ctxOf, vblob]; rfl
        · rw [hctx]; simp only []
          rw [hx'1]; dsimp only
          unfold Spec.Acc.BalanceBound at hbal ⊢
          have := Spec.Acc.transferAccts_total _ _ _ _ _ o.val _ hA hdo (by rw [hD]; rfl)
          simp only [ctxOf] at hbal
          omega

/-- `transfer` also returns `SelfInv`. -/
theorem host_transfer_keeps {M : Type} (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop)
    (hok : MemOK inst R) (gas : U64) (regs : Std.Array U64 13#usize) (m : M) (μ : PVM.Memory)
    (hR : R m μ) (params : jam_work.Params) (env : JAM.AccEnv)
    (henv : env.params = Bridge.Work.paramsOf params) (c : ctx.AccCtx) (hc : CtxInv c) (hself : SelfInv c.x)
    (hbal : Spec.Acc.BalanceBound (ctxOf c).1.state.accounts)
    (hxf : c.x.xfers.val.length < Usize.max) (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.host_transfer inst gas regs m params c ⦃ r =>
      AgreesAcc R r (JAM.AccHost.transfer env gas.val (regsOf regs) μ (ctxOf c)) ∧ CtxInv r.2.2.2 ∧
      SelfInv r.2.2.2.x ∧ Spec.Acc.BalanceBound (ctxOf r.2.2.2).1.state.accounts ⦄ := by
  apply WP.spec_mono (host_transfer_spec inst R hok gas regs m μ hR params env henv c hc hbal hxf h64)
  rintro r ⟨hA, hC, _⟩
  refine ⟨hA, hC, keeps_of_agree c r.2.2.2 _ (Or.inr (congrArg Prod.fst hA.2.2.2.2)) ?_ hbal⟩
  exact Spec.Acc.transfer_keeps env gas.val (regsOf regs) μ (ctxOf c) hself

/-- `transfer` at the page memory (a witness: `hbal` and `hxf` are about the context only). -/
theorem host_transfer_model (gas : U64) (regs : Std.Array U64 13#usize) (m : jam_pvm.memory.Memory)
    (μ : PVM.Memory) (hR : memRel m μ) (params : jam_work.Params) (env : JAM.AccEnv)
    (henv : env.params = Bridge.Work.paramsOf params) (c : ctx.AccCtx) (hc : CtxInv c)
    (hbal : Spec.Acc.BalanceBound (ctxOf c).1.state.accounts)
    (hxf : c.x.xfers.val.length < Usize.max) (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.host_transfer jam_pvm.memory.Memory.Insts.Jam_pvmMemMem gas regs m params c ⦃ r =>
      AgreesAcc memRel r (JAM.AccHost.transfer env gas.val (regsOf regs) μ (ctxOf c)) ∧ CtxInv r.2.2.2 ∧
      Spec.Acc.BalanceBound (ctxOf r.2.2.2).1.state.accounts ⦄ :=
  host_transfer_spec _ memRel Refines.JamPvm.memory_memOK gas regs m μ hR params env henv c hc hbal hxf h64

end Refines.JamAccumulate
