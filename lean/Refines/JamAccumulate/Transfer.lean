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

end Refines.JamAccumulate
