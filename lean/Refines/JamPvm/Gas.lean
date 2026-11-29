import Generated.JamPvm.Funs
import Bridge.JamPvm.Gas
import Spec.JamPvm.Gas
import Bridge.JamPvm.Instr
import Bridge.JamPvm.Program
import Refines.JamPvm.Operands
import Refines.JamPvm.Decode
import Spec.JamPvm.Operands

/-! # The Rust gas model refines jam-lean's (GP v0.8.1 §A.9–§A.10)

`crates/jam-pvm/src/gas.rs` against jam-lean's `PVM.Gas` and `PVM.Tables.costRow?`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamPvm.Gas

open jam_pvm Bridge.Pvm.Gas

/-- Whether the Rust table's row for opcode `n` is the Spec table's (as a `Bool`, for the
    kernel). -/
def costRowAgrees (n : Nat) : Bool :=
  match (gas.cost_row ⟨BitVec.ofNat 8 n⟩).match with
  | .ok o => decide (o.map costRow = Spec.Pvm.Gas.costTable n)
  | _ => false

set_option maxRecDepth 100000 in
/-- The Rust table and the Spec table agree on every opcode, checked by kernel evaluation
    (`decide +kernel`, kernel evaluation only). -/
theorem costRowAgrees_all : ∀ n : Fin 256, costRowAgrees n.val = true := by
  decide +kernel

/-- The cost table: for every opcode, the Rust `cost_row op` returns exactly jam-lean's
    `PVM.costRow? op`, read through `Bridge.Pvm.Gas.costRow`. -/
theorem cost_row_spec (op : U8) :
    gas.cost_row op ⦃ o => o.map costRow = PVM.costRow? op.val ⦄ := by
  have hb : op.val < 256 := by have := op.hBounds; simpa using this
  have h := costRowAgrees_all ⟨op.val, hb⟩
  have hop : (⟨BitVec.ofNat 8 op.val⟩ : U8) = op := by
    apply UScalar.eq_of_val_eq
    show (BitVec.ofNat 8 op.val).toNat = op.val
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  simp only [costRowAgrees, hop] at h
  split at h
  · rename_i o ho
    rw [Result.match.isOk] at ho
    rw [ho, WP.spec_ok, Spec.Pvm.Gas.costRow?_eq_costTable ⟨op.val, hb⟩]
    simpa using h
  · cases h


/-! ## Register sets of an instruction -/

open Bridge.Pvm (reg Instr.toLean)

@[step] theorem reg_bit_spec (r : instr.Reg) : gas.reg_bit r ⦃ b => b.val = 2 ^ (reg r).val ⦄ := by
  cases r <;> simp [gas.reg_bit, reg]

@[step] theorem set1_spec (a : instr.Reg) :
    gas.set1 a ⦃ b => b.val = (PVM.RegSet.ofList [reg a]).bits ⦄ := by
  unfold gas.set1
  step*
  simp [Spec.Pvm.Gas.ofList_one, *]

@[step] theorem set2_spec (a b : instr.Reg) :
    gas.set2 a b ⦃ r => r.val = (PVM.RegSet.ofList [reg a, reg b]).bits ⦄ := by
  unfold gas.set2
  step with reg_bit_spec
  step
  step with reg_bit_spec
  simp [Spec.Pvm.Gas.ofList_two, *]

@[step] theorem set3_spec (a b d : instr.Reg) :
    gas.set3 a b d ⦃ r => r.val = (PVM.RegSet.ofList [reg a, reg b, reg d]).bits ⦄ := by
  unfold gas.set3
  step with reg_bit_spec
  step
  step with reg_bit_spec
  step
  step with reg_bit_spec
  simp [Spec.Pvm.Gas.ofList_three, *]


theorem regSet_eq_iff (b : U16) (r : PVM.RegSet) : regSet b = r ↔ b.val = r.bits := by
  cases r; simp [regSet]

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
open Spec.Pvm.Gas in
/-- $\check{s}$: the Rust `src ins` is exactly jam-lean's `Instr.src` of the instruction. -/
theorem src_spec (ins : instr.Instr) :
    gas.src ins ⦃ b => regSet b = (Instr.toLean ins).src ⦄ := by
  rw [show ∀ i : PVM.Instr, i.src = PVM.RegSet.ofList i.srcRegs from src_eq]
  cases ins <;> simp only [gas.src, Instr.toLean, srcRegs_noArgs, srcRegs_oneImm,
    srcRegs_regExtImm, srcRegs_twoImm, srcRegs_oneOffset, srcRegs_regImm, srcRegs_regTwoImm,
    srcRegs_regImmOffset, srcRegs_twoReg, srcRegs_twoRegImm, srcRegs_twoRegOffset,
    srcRegs_twoRegTwoImm, srcRegs_threeReg]
  all_goals simp only [regSet_eq_iff]
  all_goals try split
  all_goals first
    | (simp [WP.spec_ok, ofList_nil]; done)
    | (step with set1_spec; simp_all [Bridge.Pvm.RegImmOp.toLean, Bridge.Pvm.RegImmOffsetOp.toLean,
        Bridge.Pvm.TwoRegImmOp.toLean, Bridge.Pvm.ThreeRegOp.toLean]; done)
    | (step with set2_spec; simp_all [Bridge.Pvm.RegImmOp.toLean, Bridge.Pvm.RegImmOffsetOp.toLean,
        Bridge.Pvm.TwoRegImmOp.toLean, Bridge.Pvm.ThreeRegOp.toLean]; done)
    | (step with set3_spec; simp_all [Bridge.Pvm.ThreeRegOp.toLean]; done)
    | (simp [WP.spec_ok, ofList_nil, Bridge.Pvm.RegImmOp.toLean, Bridge.Pvm.RegImmOffsetOp.toLean,
        Bridge.Pvm.TwoRegImmOp.toLean, Bridge.Pvm.ThreeRegOp.toLean]; done)


set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
open Spec.Pvm.Gas in
/-- $\check{r}$: the Rust `dst ins` is exactly jam-lean's `Instr.dst` of the instruction. -/
theorem dst_spec (ins : instr.Instr) :
    gas.dst ins ⦃ b => regSet b = (Instr.toLean ins).dst ⦄ := by
  rw [show ∀ i : PVM.Instr, i.dst = PVM.RegSet.ofList i.dstRegs from dst_eq]
  cases ins <;> simp only [gas.dst, Instr.toLean, dstRegs_noArgs, dstRegs_oneImm,
    dstRegs_regExtImm, dstRegs_twoImm, dstRegs_oneOffset, dstRegs_regImm, dstRegs_regTwoImm,
    dstRegs_regImmOffset, dstRegs_twoReg, dstRegs_twoRegImm, dstRegs_twoRegOffset,
    dstRegs_twoRegTwoImm, dstRegs_threeReg]
  all_goals simp only [regSet_eq_iff]
  all_goals try split
  all_goals first
    | (simp [WP.spec_ok, ofList_nil]; done)
    | (step with set1_spec; simp_all [Bridge.Pvm.RegImmOp.toLean, Bridge.Pvm.RegImmOffsetOp.toLean,
        Bridge.Pvm.TwoRegImmOp.toLean, Bridge.Pvm.ThreeRegOp.toLean]; done)
    | (step with set2_spec; simp_all [Bridge.Pvm.RegImmOp.toLean, Bridge.Pvm.RegImmOffsetOp.toLean,
        Bridge.Pvm.TwoRegImmOp.toLean, Bridge.Pvm.ThreeRegOp.toLean]; done)
    | (step with set3_spec; simp_all [Bridge.Pvm.ThreeRegOp.toLean]; done)
    | (simp [WP.spec_ok, ofList_nil, Bridge.Pvm.RegImmOp.toLean, Bridge.Pvm.RegImmOffsetOp.toLean,
        Bridge.Pvm.TwoRegImmOp.toLean, Bridge.Pvm.ThreeRegOp.toLean]; done)



open Spec.Pvm.Gas in
/-- The $(r_A, r_D)$ that $\mathfrak{P}_S$ compares: the Rust `regs_ad ins` is jam-lean's
    `Instr.regsAD?`. -/
theorem regs_ad_spec (ins : instr.Instr) :
    gas.regs_ad ins ⦃ o => o.map (fun p => (reg p.1, reg p.2)) = (Instr.toLean ins).regsAD? ⦄ := by
  cases ins <;> simp only [gas.regs_ad, Instr.toLean, regsAD?_twoReg, regsAD?_threeReg,
    WP.spec_ok, Option.map_some, Option.map_none] <;>
    exact (regsAD?_other _ (by intros; simp) (by intros; simp)).symm

open Spec.Pvm.Gas in
/-- The static target $\mathfrak{b}$ reads: the Rust `branch_target ins` is jam-lean's
    `Instr.branchTarget?`. -/
theorem branch_target_spec (ins : instr.Instr) :
    gas.branch_target ins ⦃ o => o.map (fun y => y.val) = (Instr.toLean ins).branchTarget? ⦄ := by
  cases ins <;> simp only [gas.branch_target, Instr.toLean, branchTarget?_regImmOffset,
    branchTarget?_twoRegOffset, WP.spec_ok, Option.map_some, Option.map_none] <;>
    exact (branchTarget?_other _ (by intros; simp) (by intros; simp)).symm


/-! ## Units and the simulation state -/

@[step] theorem sat_sub_spec (a b : U64) : gas.sat_sub a b ⦃ r => r.val = a.val - b.val ⦄ := by
  unfold gas.sat_sub
  split
  · step*
  · simp only [WP.spec_ok]; scalar_tac

/-- Units `-` (truncating, as jam-lean's `Nat` subtraction). -/
@[step] theorem units_sub_spec (a b : gas.Units) :
    gas.units_sub a b ⦃ r => units r = units a - units b ⦄ := by
  unfold gas.units_sub
  step*
  simp [units, Spec.Pvm.Gas.units_sub, *]

/-- Units `+`, when no field overflows a `u64`. -/
@[step] theorem units_add_spec (a b : gas.Units)
    (h1 : a.alu.val + b.alu.val ≤ U64.max) (h2 : a.load.val + b.load.val ≤ U64.max)
    (h3 : a.store.val + b.store.val ≤ U64.max) (h4 : a.mul.val + b.mul.val ≤ U64.max)
    (h5 : a.div.val + b.div.val ≤ U64.max) :
    gas.units_add a b ⦃ r => units r = units a + units b ⦄ := by
  unfold gas.units_add
  step*
  simp [units, Spec.Pvm.Gas.units_add, *]

/-- Units `≤` (memberwise). -/
@[step] theorem units_le_spec (a b : gas.Units) :
    gas.units_le a b ⦃ r => r = (units a).le (units b) ⦄ := by
  unfold gas.units_le
  simp only [Spec.Pvm.Gas.units_le, units]
  step*

/-- $\mathbf{x}^{\text{init}}$: the Rust `sim_init i` is jam-lean's `Sim.init i`. -/
theorem sim_init_spec (i : Usize) : gas.sim_init i ⦃ x => simState x = PVM.Sim.init i.val ⦄ := by
  unfold gas.sim_init gas.units_initial
  simp [simState, units, Spec.Pvm.Gas.init_eq]


theorem is_empty_spec (st : gas.RobState) :
    gas.is_empty st ⦃ b => b = (robState st == .none) ⦄ := by
  cases st <;> simp [gas.is_empty, robState]

@[step] theorem live_loop_spec (x : gas.SimState) (n j : Usize) (hj : j.val ≤ x.rob.length)
    (hn : n.val ≤ j.val) :
    gas.live_loop x n j ⦃ r => r.val = n.val +
      ((x.rob.val.drop j.val).map robEntry).countP (fun e => e.state != .none) ⦄ := by
  unfold gas.live_loop
  dsimp only
  split
  · have hlt : j.val < x.rob.val.length := by scalar_tac
    step
    step with is_empty_spec
    have hd : x.rob.val.drop j.val = x.rob.val[j.val] :: x.rob.val.drop (j.val + 1) :=
      List.drop_eq_getElem_cons hlt
    have hst : (robEntry x.rob.val[j.val]).state = robState x.rob.val[j.val].state := rfl
    split
    · step*
      rw [r_post, j1_post, hd, List.map_cons, List.countP_cons, hst]
      simp_all
    · step*
      rw [r_post, n1_post, j1_post, hd, List.map_cons, List.countP_cons, hst]
      simp_all
      omega
  · have : j.val = x.rob.length := by scalar_tac
    simp_all
termination_by x.rob.length - j.val
decreasing_by all_goals (have : (1#usize).val = 1 := rfl; scalar_tac)

/-- $l$: the Rust `live x` counts the live entries, as jam-lean's `Sim.live`. -/
theorem live_spec (x : gas.SimState) : gas.live x ⦃ r => r.val = PVM.Sim.live (simState x) ⦄ := by
  unfold gas.live
  step*
  rw [r_post, Spec.Pvm.Gas.live_eq]
  simp [simState]


/-! ## Evaluating the cost table -/

open Bridge.Pvm (programOf byteArray) in
/-- $\zeta$ at an integer index: the Rust `zeta_int code t` is jam-lean's `zetaInt`. -/
theorem zeta_int_spec (prog : program.Program) (t : I128) :
    gas.zeta_int prog.code t ⦃ r => r.val = (programOf prog).zetaInt t.val ⦄ := by
  unfold gas.zeta_int
  rw [Spec.Pvm.Gas.zetaInt_eq, Spec.Pvm.zeta_eq]
  split
  · rename_i h
    simp only [WP.spec_ok]
    have : t.val < 0 := by scalar_tac
    simp [this]
  · rename_i h
    have ht : 0 ≤ t.val := by scalar_tac
    have htb : t.val < 2 ^ 127 := by have := t.hBounds; scalar_tac
    have hcl : prog.code.val.length ≤ Usize.max := prog.code.length_ineq
    have hum : Usize.max < 2 ^ 64 := Bridge.Pvm.usize_max_lt
    have hsz : Usize.max < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
    have htn : (t.val.toNat : Int) = t.val := Int.toNat_of_nonneg ht
    have hnt : ¬ t.val < 0 := by omega
    simp only [hnt, ite_false]
    have hcastU128 : (IScalar.hcast UScalarTy.U128 t).val = t.val.toNat := by
      have h128 : UScalarTy.U128.numBits = 128 := rfl
      rw [IScalar.hcast_val_eq, h128, Int.emod_eq_of_lt ht (by omega)]
    have hcastLen : (UScalar.cast UScalarTy.U128 prog.code.len).val = prog.code.val.length := by
      have h128 : UScalarTy.U128.numBits = 128 := rfl
      rw [UScalar.cast_val_eq, Slice.len_val, h128]
      exact Nat.mod_eq_of_lt (show prog.code.val.length < 2 ^ 128 by omega)
    have h2 : ((2 ^ UScalarTy.Usize.numBits : Nat) : Int) = (2 : Int) ^ UScalarTy.Usize.numBits := by
      push_cast; rfl
    step*
    · have hi : i.val = t.val.toNat := by rw [i_post]; exact hcastU128
      have hi2 : i2.val = prog.code.val.length := by rw [i2_post]; exact hcastLen
      have : i.val < i2.val := ‹i < i2›
      have hlt : t.val < (2 : Int) ^ UScalarTy.Usize.numBits := by omega
      rw [i3_post, IScalar.hcast_val_eq, Int.emod_eq_of_lt ht hlt]
      simp only [Slice.length]; omega
    · have hi : i.val = t.val.toNat := by rw [i_post]; exact hcastU128
      have hi2 : i2.val = prog.code.val.length := by rw [i2_post]; exact hcastLen
      have : i.val < i2.val := ‹i < i2›
      have hlt' : t.val.toNat < prog.code.val.length := by omega
      have hlt : t.val < (2 : Int) ^ UScalarTy.Usize.numBits := by omega
      have hi3 : i3.val = t.val.toNat := by
        rw [i3_post, IScalar.hcast_val_eq, Int.emod_eq_of_lt ht hlt]
      have hc : t.val.toNat < (Bridge.Pvm.programOf prog).code.size := by
        rw [Bridge.Pvm.programOf_code, Bridge.Pvm.byteArray_size]; exact hlt'
      rw [dif_pos hc]
      have := Bridge.Pvm.byteArray_getElem_toNat prog.code t.val.toNat (by simpa using hc)
      simp only [Bridge.Pvm.programOf_code]
      rw [this, r_post]
      simp only [hi3]
    · have hi : i.val = t.val.toNat := by rw [i_post]; exact hcastU128
      have hi2 : i2.val = prog.code.val.length := by rw [i2_post]; exact hcastLen
      have : ¬ i.val < i2.val := ‹¬ i < i2›
      have hc : ¬ t.val.toNat < (Bridge.Pvm.programOf prog).code.size := by
        rw [Bridge.Pvm.programOf_code, Bridge.Pvm.byteArray_size]; simp only [Slice.length]; omega
      rw [dif_neg hc]; rfl


theorem cheap_spec (n : U8) : gas.cheap n ⦃ b => b = (n.val == 2 || n.val == 0) ⦄ := by
  unfold gas.cheap
  step*

open Bridge.Pvm (programOf) in
/-- $\mathfrak{b}$: the Rust `branch_cost prog i t` is jam-lean's `branchCost`. -/
theorem branch_cost_spec (prog : program.Program) (i : Usize) (t : I128) :
    gas.branch_cost prog i t ⦃ r => r.val = (programOf prog).branchCost i.val t.val ⦄ := by
  unfold gas.branch_cost
  step with Refines.JamPvm.skip_spec (programOf prog) prog.mask (by simp) i
  have hs := Spec.Pvm.Gas.skip_le (programOf prog) i.val
  step
  step with Refines.JamPvm.zeta_spec (programOf prog) prog.code (by simp) i i1
  step with cheap_spec
  rw [Spec.Pvm.Gas.branchCost_eq, Spec.Pvm.Gas.next_eq]
  have hz : (programOf prog).zeta (i.val + 1 + (programOf prog).skip i.val) = i2.val := by
    rw [i2_post, i1_post, s_post, Nat.add_assoc]
  rw [hz, ← b_post]
  split
  · rename_i hb; simp [hb]
  · rename_i hb
    step with zeta_int_spec
    step with cheap_spec
    split <;> simp_all


theorem reg_eq_spec (a b : instr.Reg) : gas.reg_eq a b ⦃ r => r = decide (reg a = reg b) ⦄ := by
  cases a <;> cases b <;> simp [gas.reg_eq, gas.reg_bit, reg] <;> decide

open Bridge.Pvm (programOf) in
/-- Evaluating a cost-table cell: the Rust `eval_cost prog i ins e` is jam-lean's `evalCost`. -/
theorem eval_cost_spec (prog : program.Program) (i : Usize) (ins : instr.Instr) (e : gas.CostExpr) :
    gas.eval_cost prog i ins e ⦃ r =>
      r.val = (programOf prog).evalCost i.val (Instr.toLean ins) (costExpr e) ⦄ := by
  cases e with
  | Const n => simp [gas.eval_cost, costExpr, Spec.Pvm.Gas.evalCost_const]
  | Overlap a b =>
    simp only [gas.eval_cost, costExpr, Spec.Pvm.Gas.evalCost_overlap]
    step with src_spec as ⟨x, hx⟩
    step with dst_spec as ⟨y, hy⟩
    rw [regSet_eq_iff] at hx hy
    rw [← hx, ← hy]
    step*
    rename_i hz
    have h0 : i3.val = 0 := by simpa using hz
    have hv : x.val &&& y.val = 0 := by rw [← UScalar.val_and, ← i3_post, h0]
    simp [hv]
  | OverlapShift a b =>
    simp only [gas.eval_cost, costExpr, Spec.Pvm.Gas.evalCost_overlapShift]
    step with regs_ad_spec as ⟨o, ho⟩
    rw [← ho]
    cases o with
    | none => simp
    | some p =>
      obtain ⟨ra, rd⟩ := p
      simp only [Option.map_some]
      step with reg_eq_spec
      split <;> simp_all
  | Memory => simp [gas.eval_cost, costExpr, Spec.Pvm.Gas.evalCost_memory, gas.MEMORY_COST]
  | Branch =>
    simp only [gas.eval_cost, costExpr, Spec.Pvm.Gas.evalCost_branch]
    step with branch_target_spec as ⟨o, ho⟩
    rw [← ho]
    cases o with
    | none =>
      simp only [Option.map_none, Option.getD_none]
      step with branch_cost_spec
      simp_all
    | some y =>
      simp only [Option.map_some, Option.getD_some]
      step with branch_cost_spec
      exact r_post


open Bridge.Pvm (programOf) in
/-- $(\check{c}, \check{d}, \check{x})$: the Rust `instr_cost prog i` is jam-lean's `instrCost?`, the
    decoded instruction and its evaluated cost. -/
theorem instr_cost_spec (prog : program.Program) (i : Usize) :
    gas.instr_cost prog i ⦃ o => o.map (fun p => (Instr.toLean p.1, instrCost p.2)) =
      (programOf prog).instrCost? i.val ⦄ := by
  unfold gas.instr_cost
  rw [Spec.Pvm.Gas.instrCost?_eq]
  step with Refines.JamPvm.decode_spec (programOf prog) prog.code prog.mask (by simp) (by simp) i
    as ⟨d, hd⟩
  rw [← hd]
  cases d with
  | none => simp
  | some ins =>
    simp only [Option.map_some, Option.bind_some]
    step with Refines.JamPvm.zeta_spec (programOf prog) prog.code (by simp) i 0#usize as ⟨z, hz⟩
    step with cost_row_spec as ⟨row, hrow⟩
    simp only [Nat.add_zero] at hz
    rw [hz] at hrow
    rw [← hrow]
    cases row with
    | none => simp
    | some row =>
      simp only [Option.map_some]
      step with eval_cost_spec as ⟨c1, h1⟩
      step with eval_cost_spec as ⟨c2, h2⟩
      step with eval_cost_spec as ⟨c3, h3⟩
      step with eval_cost_spec as ⟨c4, h4⟩
      step with eval_cost_spec as ⟨c5, h5⟩
      step with eval_cost_spec as ⟨c6, h6⟩
      step with eval_cost_spec as ⟨c7, h7⟩
      simp [instrCost, units, costRow, *]

end Refines.JamPvm.Gas
