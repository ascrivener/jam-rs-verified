import Refines.JamAccumulate.Outer
import Refines.JamAccumulate.HandlerSim
import Spec.JamAccumulate.PsiA
import Spec.JamPvm.PsiMSim

/-! # Ψ_A refines jam-lean's (GP v0.8.1 eq. `accinvocation`)

`crates/jam-accumulate/src/psi_a.rs` against jam-lean's `psiA` (through `Spec.Acc.psiA_eq`,
`psiARun_eq`, `initImplications_eq`). $\Psi_M$ is the `Invoke` parameter (`InvokeRefinesInv`, #147),
the handler the accumulation child's `AccHandler` (`acc_handler_refines`, `acc_handler_step`), related to
jam-lean's `accHostFn` by `Spec.Pvm.psiM_sim`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamAccumulate.PsiA

open jam_accumulate Bridge Bridge.Account Bridge.JamCollections Bridge.Acc Bridge.Work
  Refines.JamCollections

/-! ## Crediting the incoming transfers -/

/-- The balance and supervisor-balance totals of the transfers among `l`. -/
def balIn (l : List JAM.AccumulateInput) : Nat :=
  (((Spec.Acc.xfersIn l).filter (!·.destSupervisor)).map (·.amount)).sum

def supIn (l : List JAM.AccumulateInput) : Nat :=
  (((Spec.Acc.xfersIn l).filter (·.destSupervisor)).map (·.amount)).sum

theorem xfersIn_cons_transfer (x : JAM.DeferredTransfer) (l : List JAM.AccumulateInput) :
    Spec.Acc.xfersIn (.transfer x :: l) = x :: Spec.Acc.xfersIn l := rfl

theorem xfersIn_cons_operand (o : JAM.OperandTuple) (l : List JAM.AccumulateInput) :
    Spec.Acc.xfersIn (.operand o :: l) = Spec.Acc.xfersIn l := rfl

/-- One input's balance and supervisor-balance credit, and whether it is a transfer. -/
def balOf : JAM.AccumulateInput → Nat
  | .transfer x => if x.destSupervisor then 0 else x.amount
  | .operand _ => 0

def supOf : JAM.AccumulateInput → Nat
  | .transfer x => if x.destSupervisor then x.amount else 0
  | .operand _ => 0

def isXferOf : JAM.AccumulateInput → Bool
  | .transfer _ => true
  | .operand _ => false

theorem balIn_cons (i : JAM.AccumulateInput) (l : List JAM.AccumulateInput) :
    balIn (i :: l) = balOf i + balIn l := by
  cases i with
  | operand o => simp [balIn, balOf, xfersIn_cons_operand]
  | transfer x => cases h : x.destSupervisor <;> simp [balIn, balOf, xfersIn_cons_transfer, h]

theorem supIn_cons (i : JAM.AccumulateInput) (l : List JAM.AccumulateInput) :
    supIn (i :: l) = supOf i + supIn l := by
  cases i with
  | operand o => simp [supIn, supOf, xfersIn_cons_operand]
  | transfer x => cases h : x.destSupervisor <;> simp [supIn, supOf, xfersIn_cons_transfer, h]

theorem xfersIn_isEmpty_cons (i : JAM.AccumulateInput) (l : List JAM.AccumulateInput) :
    (!(Spec.Acc.xfersIn (i :: l)).isEmpty) = (isXferOf i || !(Spec.Acc.xfersIn l).isEmpty) := by
  cases i with
  | operand o => simp [isXferOf, xfersIn_cons_operand]
  | transfer x => simp [isXferOf, xfersIn_cons_transfer]

theorem bal_amount_spec (i : jam_work.AccumulateInput) :
    psi_a.bal_amount i ⦃ r => r.val = balOf (inputOf i) ⦄ := by
  unfold psi_a.bal_amount
  cases i with
  | Operand o => simp [balOf, inputOf]
  | Transfer t => cases h : t.dest_supervisor <;> simp [balOf, inputOf, transferOf, h]

theorem sup_amount_spec (i : jam_work.AccumulateInput) :
    psi_a.sup_amount i ⦃ r => r.val = supOf (inputOf i) ⦄ := by
  unfold psi_a.sup_amount
  cases i with
  | Operand o => simp [supOf, inputOf]
  | Transfer t => cases h : t.dest_supervisor <;> simp [supOf, inputOf, transferOf, h]

theorem is_transfer_spec (i : jam_work.AccumulateInput) :
    psi_a.is_transfer i ⦃ r => r = isXferOf (inputOf i) ⦄ := by
  unfold psi_a.is_transfer
  cases i <;> simp [isXferOf, inputOf]

theorem transfer_sums_loop_spec (inputs : Slice jam_work.AccumulateInput) (tb ts : U64) (any : Bool)
    (k : Usize) (hk : k.val ≤ inputs.length)
    (hb : tb.val + balIn ((inputs.val.drop k.val).map inputOf) < 2 ^ 64)
    (hs : ts.val + supIn ((inputs.val.drop k.val).map inputOf) < 2 ^ 64) :
    psi_a.transfer_sums_loop inputs tb ts any k ⦃ r =>
      r.1.val = tb.val + balIn ((inputs.val.drop k.val).map inputOf) ∧
      r.2.1.val = ts.val + supIn ((inputs.val.drop k.val).map inputOf) ∧
      r.2.2 = (any || !(Spec.Acc.xfersIn ((inputs.val.drop k.val).map inputOf)).isEmpty) ⦄ := by
  unfold psi_a.transfer_sums_loop
  simp only []
  split
  · have hlt : k.val < inputs.val.length := by scalar_tac
    step as ⟨ai, hai⟩
    have hdrop : (inputs.val.drop k.val).map inputOf =
        inputOf ai :: (inputs.val.drop (k.val + 1)).map inputOf := by
      rw [List.drop_eq_getElem_cons hlt, ← hai]; rfl
    rw [hdrop, balIn_cons] at hb; rw [hdrop, supIn_cons] at hs
    rw [hdrop, balIn_cons, supIn_cons, xfersIn_isEmpty_cons]
    step with bal_amount_spec ai as ⟨i1, hi1⟩
    step as ⟨tb1, htb1⟩
    step with sup_amount_spec ai as ⟨i2, hi2⟩
    step as ⟨ts1, hts1⟩
    have hany : (if any then ok true else psi_a.is_transfer ai) ⦃ r =>
        r = (any || isXferOf (inputOf ai)) ⦄ := by
      split
      · simp_all
      · apply WP.spec_mono (is_transfer_spec ai); intro r hr; simp_all
    step with hany as ⟨any1, hany1⟩
    step as ⟨k1, hk1⟩
    apply WP.spec_mono (transfer_sums_loop_spec inputs tb1 ts1 any1 k1 (by scalar_tac)
      (by rw [hk1, htb1, hi1]; omega) (by rw [hk1, hts1, hi2]; omega))
    intro r hr
    rw [hk1, htb1, hi1, hts1, hi2, hany1] at hr
    refine ⟨by rw [hr.1]; omega, by rw [hr.2.1]; omega, by rw [hr.2.2]; simp [Bool.or_assoc]⟩
  · simp only [WP.spec_ok]
    simp [List.drop_eq_nil_of_le (show inputs.val.length ≤ k.val by scalar_tac), balIn, supIn,
      Spec.Acc.xfersIn]
termination_by inputs.length - k.val
decreasing_by all_goals scalar_decr_tac

theorem transfer_sums_spec (inputs : Slice jam_work.AccumulateInput)
    (hb : balIn (inputs.val.map inputOf) < 2 ^ 64) (hs : supIn (inputs.val.map inputOf) < 2 ^ 64) :
    psi_a.transfer_sums inputs ⦃ r =>
      r.1.val = balIn (inputs.val.map inputOf) ∧ r.2.1.val = supIn (inputs.val.map inputOf) ∧
      r.2.2 = !(Spec.Acc.xfersIn (inputs.val.map inputOf)).isEmpty ⦄ := by
  unfold psi_a.transfer_sums
  apply WP.spec_mono (transfer_sums_loop_spec inputs 0#u64 0#u64 false 0#usize (by simp)
    (by simpa using hb) (by simpa using hs))
  intro r hr; simpa using hr

end Refines.JamAccumulate.PsiA
