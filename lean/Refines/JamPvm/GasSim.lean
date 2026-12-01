import Refines.JamPvm.Gas
import Spec.JamPvm.GasSim
import Refines.JamPvm.Terminator
import Refines.JamPvm.Control

/-! # The Rust pipeline simulation refines jam-lean's $\mathfrak{X}$ (GP v0.8.1 §A.9)

`crates/jam-pvm/src/gas.rs` (the simulation half) against jam-lean's `PVM.Sim` and
`PVM.Program.blockCost`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamPvm.Gas

open jam_pvm Bridge.Pvm.Gas

theorem u64_decide_eq_zero (c : U64) : decide (c = 0#u64) = (c.val == 0) := by
  by_cases h : c.val = 0
  · have : c = 0#u64 := UScalar.eq_of_val_eq (by simp [h])
    simp [this]
  · have : c ≠ 0#u64 := fun e => h (by simp [e])
    simp [this, h]

/-! ## $\mathfrak{S}$: the entry ready to start -/

@[step] theorem dep_done_spec (rob : alloc.vec.Vec gas.RobEntry) (X : PVM.SimState)
    (hX : X.rob = rob.val.map robEntry) (k : Usize) :
    gas.dep_done rob k ⦃ b => b = PVM.Sim.depDone X k.val ⦄ := by
  unfold gas.dep_done
  rw [Spec.Pvm.Gas.depDone_eq, hX]
  by_cases hk : k.val < rob.length
  · rw [dif_pos (by simpa using hk)]
    simp only [show k < rob.len from hk, if_true]
    step*
    simp only [List.getElem_map, robEntry, re_post]
    exact u64_decide_eq_zero _
  · rw [dif_neg (by simpa using hk)]
    simp only [show ¬ k < rob.len from hk, if_false, WP.spec_ok]

@[step] theorem deps_done_loop_spec (rob : alloc.vec.Vec gas.RobEntry) (X : PVM.SimState)
    (hX : X.rob = rob.val.map robEntry) (deps : alloc.vec.Vec Usize) (i : Usize)
    (hi : i.val ≤ deps.length) :
    gas.deps_done_loop rob deps i ⦃ b =>
      b = ((deps.val.drop i.val).map (·.val)).all (PVM.Sim.depDone X) ⦄ := by
  unfold gas.deps_done_loop
  dsimp only
  split
  · have hlt : i.val < deps.val.length := by scalar_tac
    have hd : deps.val.drop i.val = deps.val[i.val] :: deps.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hlt
    simp only [hd, List.map_cons, List.all_cons]
    step*
  · have : i.val = deps.length := by scalar_tac
    simp_all
termination_by deps.length - i.val
decreasing_by all_goals (have : (1#usize).val = 1 := rfl; scalar_tac)

@[step] theorem deps_done_spec (rob : alloc.vec.Vec gas.RobEntry) (X : PVM.SimState)
    (hX : X.rob = rob.val.map robEntry) (deps : alloc.vec.Vec Usize) :
    gas.deps_done rob deps ⦃ b => b = (deps.val.map (·.val)).all (PVM.Sim.depDone X) ⦄ := by
  unfold gas.deps_done
  step with deps_done_loop_spec rob X hX deps 0#usize (by simp)
  simp_all

@[step] theorem is_exe_spec (st : gas.RobState) :
    gas.is_exe st ⦃ b => b = (robState st == .exe) ⦄ := by
  cases st <;> simp [gas.is_exe, robState]

@[step] theorem is_dec_spec (st : gas.RobState) :
    gas.is_dec st ⦃ b => b = (robState st == .dec) ⦄ := by
  cases st <;> simp [gas.is_dec, robState]

@[step] theorem is_done_spec (st : gas.RobState) :
    gas.is_done st ⦃ b => b = (robState st == .fin || robState st == .none) ⦄ := by
  cases st <;> simp [gas.is_done, robState]

@[step] theorem is_wait_spec (st : gas.RobState) :
    gas.is_wait st ⦃ b => b = (robState st == .wait) ⦄ := by
  cases st <;> simp [gas.is_wait, robState]

@[step] theorem ready_to_start_loop_spec (x : gas.SimState) (j : Usize) (hj : j.val ≤ x.rob.length) :
    gas.ready_to_start_loop x j ⦃ r => r.map (·.val) =
      (List.range' j.val (x.rob.length - j.val)).find? (Spec.Pvm.Gas.readyAt (simState x)) ⦄ := by
  unfold gas.ready_to_start_loop
  dsimp only
  split
  · have hlt : j.val < x.rob.val.length := by scalar_tac
    have hr : List.range' j.val (x.rob.length - j.val) =
        j.val :: List.range' (j.val + 1) (x.rob.length - (j.val + 1)) := by
      rw [show x.rob.length - j.val = (x.rob.length - (j.val + 1)) + 1 by scalar_tac]
      rfl
    have hready : Spec.Pvm.Gas.readyAt (simState x) j.val =
        ((robState x.rob.val[j.val].state == .wait) &&
          (units x.rob.val[j.val].units).le (units x.units) &&
          (x.rob.val[j.val].deps.val.map (·.val)).all (PVM.Sim.depDone (simState x))) := by
      simp [Spec.Pvm.Gas.readyAt, simState, robEntry, List.getD_eq_getElem?_getD, hlt]
    rw [hr, List.find?_cons, hready]
    have hX : (simState x).rob = x.rob.val.map robEntry := rfl
    step*
    all_goals simp_all [List.all_eq_true]
    split <;> simp_all [List.all_eq_true]
    rename_i h
    obtain ⟨y, hy, hf⟩ := h
    simp [b2_post y hy] at hf
  · have : j.val = x.rob.length := by scalar_tac
    simp_all
termination_by x.rob.length - j.val
decreasing_by all_goals (have : (1#usize).val = 1 := rfl; scalar_tac)

/-- $\mathfrak{S}$: the Rust `ready_to_start x` is jam-lean's `Sim.readyToStart`, as an index. -/
@[step] theorem ready_to_start_spec (x : gas.SimState) :
    gas.ready_to_start x ⦃ r => r.map (·.val) = (PVM.Sim.readyToStart (simState x)).map (·.val) ⦄ := by
  unfold gas.ready_to_start
  step with ready_to_start_loop_spec x 0#usize (by simp)
  rw [r_post, Spec.Pvm.Gas.readyToStart_val, List.range_eq_range']
  simp [simState]

theorem map_set_eq_modify {α β} (f : α → β) (l : List α) (n : Nat) (hn : n < l.length) (a : α)
    (g : β → β) (hg : f a = g (f l[n])) : (l.set n a).map f = (l.map f).modify n g := by
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_map, List.getElem_set, List.getElem_modify]
    by_cases hk : n = k
    · subst hk; simp [hg]
    · simp [hk]

/-- $\mathfrak{X}''$: the Rust `start_step x n` is jam-lean's `Sim.startStep`, for `n` in the buffer. -/
@[step] theorem start_step_spec (x : gas.SimState) (n : Usize) (hn : n.val < x.rob.length) :
    gas.start_step x n ⦃ y => simState y =
      PVM.Sim.startStep (simState x) ⟨n.val, by simpa [simState] using hn⟩ ⦄ := by
  unfold gas.start_step
  step*
  rw [Spec.Pvm.Gas.startStep_eq]
  simp only [simState, PVM.SimState.mk.injEq]
  simp only [true_and]
  refine ⟨i_post, by simp_all [robEntry], ?_⟩
  rw [index_mut_back_post, alloc.vec.Vec.set_val_eq]
  apply map_set_eq_modify _ _ _ (by simpa using hn)
  simp_all [robEntry, robState]

/-! ## $\mathfrak{X}'$: decoding -/

theorem take_set_drop {α} (l : List α) (j : Nat) (hj : j < l.length) (g : α → α) :
    (l.set j (g l[j])).take (j + 1) ++ ((l.set j (g l[j])).drop (j + 1)).map g =
      l.take j ++ (l.drop j).map g := by
  rw [List.drop_eq_getElem_cons hj, List.map_cons]
  have hd : (l.set j (g l[j])).drop (j + 1) = l.drop (j + 1) := by
    apply List.ext_getElem
    · simp
    · intro k h1 h2; simp [List.getElem_set]; omega
  rw [hd]
  have : (l.set j (g l[j])).take (j + 1) = l.take j ++ [g l[j]] := by
    rw [List.take_succ, List.getElem?_set_self (by omega), List.take_set_of_le (by omega)]
    rfl
  rw [this]; simp

/-- `move_reg`'s renaming of one entry's registers, on the Rust side. -/
def renameEntry (s d : U16) (e : gas.RobEntry) : gas.RobEntry :=
  { e with regs := if (e.regs &&& s) != 0#u16 then e.regs ||| d else e.regs &&& (gas.ALL_REGS ^^^ d) }

@[step] theorem rename_regs_loop_spec (rob : alloc.vec.Vec gas.RobEntry) (s d : U16) (j : Usize)
    (hj : j.val ≤ rob.length) :
    gas.rename_regs_loop rob s d j ⦃ r =>
      r.val = rob.val.take j.val ++ (rob.val.drop j.val).map (renameEntry s d) ⦄ := by
  unfold gas.rename_regs_loop
  dsimp only
  split
  · have hlt : j.val < rob.val.length := by scalar_tac
    step
    step
    have hg : ∀ i2 : U16, (i2 = (renameEntry s d re).regs) →
        ({ rob.val[j.val] with regs := i2 } : gas.RobEntry) = renameEntry s d rob.val[j.val] := by
      intro i2 h; subst h; simp [re_post, renameEntry]
    split
    · step*
      · simp_all
      · rw [r_post, index_mut_back_post, alloc.vec.Vec.set_val_eq, j1_post, re1_post,
          hg _ (by simp_all [renameEntry]), take_set_drop _ _ hlt]
    · step*
      · simp_all
      · have hx : x = gas.ALL_REGS ^^^ d := UScalar.eq_of_val_eq (by simp [x_post])
        rw [r_post, index_mut_back_post, alloc.vec.Vec.set_val_eq, j1_post, re1_post,
          hg _ (by simp_all [renameEntry]), take_set_drop _ _ hlt]
  · have : j.val = rob.length := by scalar_tac
    simp_all
termination_by rob.length - j.val
decreasing_by all_goals (have : (1#usize).val = 1 := rfl; scalar_tac)

@[step] theorem rename_regs_spec (rob : alloc.vec.Vec gas.RobEntry) (s d : U16) :
    gas.rename_regs rob s d ⦃ r => r.val = rob.val.map (renameEntry s d) ⦄ := by
  unfold gas.rename_regs
  step with rename_regs_loop_spec rob s d 0#usize (by simp)
  simp_all

/-- $\mathfrak{X}^{\text{dec}}$'s clearing of one entry's registers, on the Rust side. -/
def clearEntry (d : U16) (e : gas.RobEntry) : gas.RobEntry :=
  { e with regs := e.regs &&& (gas.ALL_REGS ^^^ d) }

@[step] theorem clear_regs_loop_spec (rob : alloc.vec.Vec gas.RobEntry) (d : U16) (j : Usize)
    (hj : j.val ≤ rob.length) :
    gas.clear_regs_loop rob d j ⦃ r =>
      r.val = rob.val.take j.val ++ (rob.val.drop j.val).map (clearEntry d) ⦄ := by
  unfold gas.clear_regs_loop
  dsimp only
  split
  · have hlt : j.val < rob.val.length := by scalar_tac
    step*
    · simp_all
    · have hx : i1 = gas.ALL_REGS ^^^ d := UScalar.eq_of_val_eq (by simp [i1_post])
      have hg : ({ rob.val[j.val] with regs := i2 } : gas.RobEntry) = clearEntry d rob.val[j.val] := by
        simp only [clearEntry, gas.RobEntry.mk.injEq, true_and, and_true]
        apply UScalar.eq_of_val_eq; simp_all
      rw [r_post, index_mut_back_post, alloc.vec.Vec.set_val_eq, j1_post, re_post,
        hg, take_set_drop _ _ hlt]
  · have : j.val = rob.length := by scalar_tac
    simp_all
termination_by rob.length - j.val
decreasing_by all_goals (have : (1#usize).val = 1 := rfl; scalar_tac)

@[step] theorem clear_regs_spec (rob : alloc.vec.Vec gas.RobEntry) (d : U16) :
    gas.clear_regs rob d ⦃ r => r.val = rob.val.map (clearEntry d) ⦄ := by
  unfold gas.clear_regs
  step with clear_regs_loop_spec rob d 0#usize (by simp)
  simp_all

@[step] theorem deps_of_loop_spec (x : gas.SimState) (s : U16) (deps : alloc.vec.Vec Usize)
    (j : Usize) (hj : j.val ≤ x.rob.length) (hd : deps.length ≤ j.val) :
    gas.deps_of_loop x s deps j ⦃ r =>
      r.val.map (·.val) = deps.val.map (·.val) ++
        (((x.rob.val.drop j.val).zipIdx j.val).filter (fun p => (s.val &&& p.1.regs.val) != 0)).map
          (·.2) ⦄ := by
  unfold gas.deps_of_loop
  dsimp only
  split
  · have hlt : j.val < x.rob.val.length := by scalar_tac
    have hz : (x.rob.val.drop j.val).zipIdx j.val =
        (x.rob.val[j.val], j.val) :: (x.rob.val.drop (j.val + 1)).zipIdx (j.val + 1) := by
      rw [List.drop_eq_getElem_cons hlt]; rfl
    rw [hz]
    step
    step
    split
    · step*
      all_goals simp_all
    · step*
      all_goals simp_all
  · have : j.val = x.rob.length := by scalar_tac
    simp_all
termination_by x.rob.length - j.val
decreasing_by all_goals (have : (1#usize).val = 1 := rfl; scalar_tac)

theorem all_regs_val : gas.ALL_REGS.val = 8191 := by unfold gas.ALL_REGS; rfl

theorem u16_and_ne_zero (a b : U16) : (a &&& b != 0#u16) = (a.val &&& b.val != 0) := by
  have h : (a &&& b = 0#u16) ↔ (a.val &&& b.val = 0) := by
    constructor
    · intro e; simpa using congrArg UScalar.val e
    · intro e; apply UScalar.eq_of_val_eq; simpa using e
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, h]

theorem robEntry_renameEntry (s d : U16) (e : gas.RobEntry) (src dst : PVM.RegSet)
    (hs : regSet s = src) (hd : regSet d = dst) :
    robEntry (renameEntry s d e) =
      { robEntry e with regs := if (robEntry e).regs.meets src then (robEntry e).regs.union dst
          else (robEntry e).regs.diff dst } := by
  subst hs hd
  simp only [robEntry, renameEntry, regSet, Spec.Pvm.Gas.meets_mk, u16_and_ne_zero]
  split <;> simp_all [Spec.Pvm.Gas.union_mk, Spec.Pvm.Gas.diff_mk, all_regs_val]

theorem robEntry_clearEntry (d : U16) (e : gas.RobEntry) (dst : PVM.RegSet) (hd : regSet d = dst) :
    robEntry (clearEntry d e) = { robEntry e with regs := (robEntry e).regs.diff dst } := by
  subst hd
  simp [robEntry, clearEntry, regSet, Spec.Pvm.Gas.diff_mk, all_regs_val]

open Bridge.Pvm (programOf Instr.toLean) in
/-- $\mathfrak{X}^{\text{mov}}$: the Rust `decode_move` is jam-lean's `Sim.decodeMove`. -/
@[step] theorem decode_move_spec (prog : program.Program) (x : gas.SimState) (i : Usize)
    (ins : instr.Instr) (hi : i.val + 25 ≤ Usize.max) :
    gas.decode_move prog x i ins ⦃ y =>
      simState y = PVM.Sim.decodeMove (programOf prog) (simState x) i.val (Instr.toLean ins) ⦄ := by
  unfold gas.decode_move
  step with src_spec
  step with dst_spec
  step with Refines.JamPvm.next_spec prog i hi
  step*
  rw [Spec.Pvm.Gas.decodeMove_eq]
  simp only [simState, PVM.SimState.mk.injEq, Option.map_some, true_and]
  refine ⟨by simp_all, by simp_all, ?_⟩
  rw [v_post]
  simp only [List.map_map]
  apply List.map_congr_left
  intro e _
  simp only [Function.comp]
  rw [robEntry_renameEntry s d e _ _ s_post d_post]

@[step] theorem deps_of_spec (x : gas.SimState) (s : U16) :
    gas.deps_of x s ⦃ r => r.val.map (·.val) =
      ((x.rob.val.zipIdx).filter (fun p => (s.val &&& p.1.regs.val) != 0)).map (·.2) ⦄ := by
  unfold gas.deps_of
  step with deps_of_loop_spec x s (alloc.vec.Vec.new Usize) 0#usize (by simp) (by simp)
  simp_all

open Bridge.Pvm (programOf Instr.toLean) in
/-- $\mathfrak{X}^{\text{dec}}$: the Rust `decode_instr` is jam-lean's `Sim.decodeInstr`, when the code
    is shorter than `usize::MAX - 25` and the buffer can grow. -/
@[step] theorem decode_instr_spec (prog : program.Program) (x : gas.SimState) (i : Usize)
    (ins : instr.Instr) (cost : gas.InstrCost) (hc : prog.code.length + 25 ≤ Usize.max)
    (hr : x.rob.length < Usize.max) :
    gas.decode_instr prog x i ins cost ⦃ y =>
      simState y = PVM.Sim.decodeInstr (programOf prog) (simState x) i.val (Instr.toLean ins)
        (instrCost cost) ⦄ := by
  unfold gas.decode_instr
  step with dst_spec
  step with src_spec
  step with deps_of_spec
  step with clear_regs_spec
  step with Refines.JamPvm.zeta_spec (programOf prog) prog.code (by simp) i 0#usize
  step with Refines.JamPvm.is_terminator_spec
  have hrob : List.map robEntry v.val ++ [⟨PVM.RobState.dec, cost.cycles.val, deps.val.map (·.val),
      regSet d, units cost.units⟩] =
      (x.rob.val.map robEntry).map (fun e => { e with regs := e.regs.diff (Instr.toLean ins).dst }) ++
        [⟨.dec, (instrCost cost).cycles,
          ((x.rob.val.map robEntry).zipIdx.filter fun p => (Instr.toLean ins).src.meets p.1.regs).map (·.2),
          (Instr.toLean ins).dst, (instrCost cost).units⟩] := by
    simp only [instrCost]
    congr 1
    · rw [v_post, List.map_map, List.map_map]
      apply List.map_congr_left
      intro e _
      exact robEntry_clearEntry d e _ d_post
    · congr 2
      rw [deps_post, List.zipIdx_map, List.filter_map, List.map_map]
      have hf : ((fun x => (Instr.toLean ins).src.meets x.1.regs) ∘ Prod.map robEntry id) =
          (fun p : gas.RobEntry × Nat => i1.val &&& p.1.regs.val != 0) := by
        funext p
        simp [← i1_post, regSet, robEntry, Spec.Pvm.Gas.meets_mk]
      rw [hf]
      rfl
  rw [Spec.Pvm.Gas.decodeInstr_eq]
  have hz : (programOf prog).zeta i.val = i2.val := by rw [i2_post]; rfl
  split
  · step*
    have ht : PVM.isTerminator ((programOf prog).zeta i.val) = true := by rw [hz, ← b_post]; assumption
    simp only [ht, if_true]
    simp only [simState, PVM.SimState.mk.injEq, Option.map_none, true_and]
    refine ⟨by simp_all [instrCost], ?_⟩
    rw [← hrob, v1_post, List.map_append]
    rfl
  · have ht : PVM.isTerminator ((programOf prog).zeta i.val) = false := by
      rw [hz, ← b_post]; simpa using ‹¬b = true›
    have hi : i.val < prog.code.length := by
      by_contra hn
      have h0 := Spec.Pvm.Gas.zeta_of_ge (programOf prog) (i := i.val)
        (by simp only [Slice.length] at hn; simp; omega)
      rw [h0, Spec.Pvm.Gas.isTerminator_zero] at ht
      cases ht
    step with Refines.JamPvm.next_spec prog i (by omega)
    step*
    simp only [ht]
    simp only [simState, PVM.SimState.mk.injEq, Option.map_some, true_and]
    refine ⟨by simp_all, by simp_all [instrCost], ?_⟩
    rw [← hrob, v1_post, List.map_append]
    rfl

theorem move_reg_val : gas.MOVE_REG.val = 100 := by unfold gas.MOVE_REG; rfl

open Bridge.Pvm (programOf Instr.toLean byteArray_getElem_toNat) in
/-- $\mathfrak{X}'$: the Rust `decode_step` is jam-lean's `Sim.decodeStep`. -/
@[step] theorem decode_step_spec (prog : program.Program) (x : gas.SimState) (i : Usize)
    (ins : instr.Instr) (cost : gas.InstrCost) (hc : prog.code.length + 25 ≤ Usize.max)
    (hr : x.rob.length < Usize.max) :
    gas.decode_step prog x i ins cost ⦃ y =>
      simState y = PVM.Sim.decodeStep (programOf prog) (simState x) i.val (Instr.toLean ins)
        (instrCost cost) ⦄ := by
  unfold gas.decode_step
  dsimp only
  split
  · rename_i hi
    have hi' : i.val < prog.code.length := by scalar_tac
    rw [Spec.Pvm.Gas.decodeStep_eq]
    step
    have hz : (programOf prog).zeta i.val = i2.val := by
      have hlt : i.val < (programOf prog).code.size := by simp; scalar_tac
      rw [Spec.Pvm.zeta_eq, dif_pos hlt]
      exact (byteArray_getElem_toNat prog.code i.val hlt).trans (by simp_all)
    split
    · rename_i he
      rw [if_pos ⟨by simp; scalar_tac, by rw [hz, he, move_reg_val]⟩]
      step with decode_move_spec prog x i ins (by scalar_tac)
      assumption
    · rename_i he
      rw [if_neg (fun h => he (UScalar.eq_of_val_eq (by rw [← hz, h.2, move_reg_val])))]
      step with decode_instr_spec prog x i ins cost hc hr
      assumption
  · rename_i hi
    rw [Spec.Pvm.Gas.decodeStep_eq]
    rw [if_neg (fun h => hi (by have := h.1; simp at this; scalar_tac))]
    step with decode_instr_spec prog x i ins cost hc hr
    assumption

/-! ## $\mathfrak{X}'''$: advancing a cycle -/

open Spec.Pvm.Gas (freedFold) in
@[step] theorem freed_units_loop_spec (x : gas.SimState) (u : gas.Units) (j : Usize)
    (hj : j.val ≤ x.rob.length)
    (hfit : ∀ f : PVM.UnitField, f.get (freedFold ((x.rob.val.drop j.val).map robEntry) (units u)) ≤ U64.max) :
    gas.freed_units_loop x u j ⦃ r =>
      units r = freedFold ((x.rob.val.drop j.val).map robEntry) (units u) ⦄ := by
  unfold gas.freed_units_loop
  dsimp only
  split
  · have hlt : j.val < x.rob.val.length := by scalar_tac
    have hd : x.rob.val.drop j.val = x.rob.val[j.val] :: x.rob.val.drop (j.val + 1) :=
      List.drop_eq_getElem_cons hlt
    rw [hd, List.map_cons, Spec.Pvm.Gas.freedFold_cons] at hfit ⊢
    step
    step with is_exe_spec
    have hst : (robEntry x.rob.val[j.val]).state = robState x.rob.val[j.val].state := rfl
    have hcy : (robEntry x.rob.val[j.val]).cycles = x.rob.val[j.val].cycles.val := rfl
    have hun : (robEntry x.rob.val[j.val]).units = units x.rob.val[j.val].units := rfl
    rw [hst, hcy, hun] at hfit ⊢
    split
    · split
      · rename_i hb hc
        have hc' : x.rob.val[j.val].cycles.val = 1 := by simp_all
        have hcond : (robState x.rob.val[j.val].state == .exe && x.rob.val[j.val].cycles.val == 1) = true := by
          simp_all
        rw [if_pos hcond] at hfit ⊢
        have hge := fun f => (Spec.Pvm.Gas.freedFold_ge f
          ((x.rob.val.drop (j.val + 1)).map robEntry) (units u + units x.rob.val[j.val].units)).trans (hfit f)
        have h1 := hge .alu; have h2 := hge .load; have h3 := hge .store
        have h4 := hge .mul; have h5 := hge .div
        simp only [PVM.UnitField.get_add, Spec.Pvm.Gas.get_alu, Spec.Pvm.Gas.get_load,
          Spec.Pvm.Gas.get_store, Spec.Pvm.Gas.get_mul, Spec.Pvm.Gas.get_div, units] at h1 h2 h3 h4 h5
        step with units_add_spec
        step*
        all_goals simp_all
      · rename_i hb hc
        have hcond : (robState x.rob.val[j.val].state == .exe && x.rob.val[j.val].cycles.val == 1) = false := by
          simp_all
        rw [if_neg (by simp [hcond])] at hfit ⊢
        step*
        all_goals simp_all
    · rename_i hb
      have hcond : (robState x.rob.val[j.val].state == .exe && x.rob.val[j.val].cycles.val == 1) = false := by
        simp_all
      rw [if_neg (by simp [hcond])] at hfit ⊢
      step*
      all_goals simp_all
  · have : j.val = x.rob.length := by scalar_tac
    simp_all [Spec.Pvm.Gas.freedFold_nil]
termination_by x.rob.length - j.val
decreasing_by all_goals (have : (1#usize).val = 1 := rfl; scalar_tac)

theorem take_set_succ {α} (l : List α) (j : Nat) (hj : j < l.length) (a : α) :
    (l.set j a).take (j + 1) = l.take j ++ [a] := by
  rw [List.take_succ, List.getElem?_set_self (by omega), List.take_set_of_le (by omega)]
  rfl

theorem drop_set_succ {α} (l : List α) (j : Nat) (a : α) :
    (l.set j a).drop (j + 1) = l.drop (j + 1) := by
  apply List.ext_getElem
  · simp
  · intro k h1 h2; simp [List.getElem_set]; omega

theorem is_done_eq (st : gas.RobState) :
    gas.is_done st = ok (robState st == .fin || robState st == .none) := by
  cases st <;> rfl
theorem is_dec_eq (st : gas.RobState) : gas.is_dec st = ok (robState st == .dec) := by
  cases st <;> rfl
theorem is_exe_eq (st : gas.RobState) : gas.is_exe st = ok (robState st == .exe) := by
  cases st <;> rfl
theorem ite_ok_ok {α} (c : Prop) [Decidable c] (a b : α) :
    (if c then ok a else ok b : Result α) = ok (if c then a else b) := by
  split <;> rfl

open Spec.Pvm.Gas (cycEntry) in
theorem cyc_step_list (rob : List gas.RobEntry) (j : Nat) (hj : j < rob.length) (A B : gas.RobEntry)
    (ok' ok'' : Bool) (res : List PVM.RobEntry)
    (hr : res = (((rob.set j A).set j B).take (j + 1)).map robEntry ++
      List.zipWith cycEntry ((((rob.set j A).set j B).drop (j + 1)).map robEntry)
        (PVM.Sim.retiredPrefix ((((rob.set j A).set j B).drop (j + 1)).map robEntry) ok'))
    (hB : robEntry B = cycEntry (robEntry rob[j]) ok'') (hok : ok' = ok'') :
    res = (rob.take j).map robEntry ++ cycEntry (robEntry rob[j]) ok'' ::
      List.zipWith cycEntry ((rob.drop (j + 1)).map robEntry)
        (PVM.Sim.retiredPrefix ((rob.drop (j + 1)).map robEntry) ok'') := by
  rw [hr, List.set_set, take_set_succ _ _ hj, drop_set_succ, hok, List.map_append, List.map_cons,
    List.map_nil, hB]
  simp

open Spec.Pvm.Gas (cycEntry) in
@[step] theorem cycle_entries_loop_spec (rob : alloc.vec.Vec gas.RobEntry) (ok : Bool) (j : Usize)
    (hj : j.val ≤ rob.length) :
    gas.cycle_entries_loop rob ok j ⦃ r =>
      r.val.map robEntry = (rob.val.take j.val).map robEntry ++
        List.zipWith cycEntry ((rob.val.drop j.val).map robEntry)
          (PVM.Sim.retiredPrefix ((rob.val.drop j.val).map robEntry) ok) ⦄ := by
  unfold gas.cycle_entries_loop
  dsimp only
  split
  · have hlt : j.val < rob.val.length := by scalar_tac
    have hd : rob.val.drop j.val = rob.val[j.val] :: rob.val.drop (j.val + 1) :=
      List.drop_eq_getElem_cons hlt
    rw [hd, List.map_cons, Spec.Pvm.Gas.retiredPrefix_cons, List.zipWith_cons_cons]
    step
    simp only [is_done_eq, is_dec_eq, is_exe_eq, ite_ok_ok, Std.bind_tc_ok, Std.bind_ok, Std.bind_tc_eq]
    step
    subst re_post re1_post index_mut_back_post
    split
    · split
      · step*
        all_goals try (simp_all; done)
        refine cyc_step_list rob.val j.val hlt _ _ _ _ _
          (by rw [r_post, index_mut_back1_post, alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq,
            j1_post]) ?_ ?_
        · rw [re2_post]
          simp only [alloc.vec.Vec.set_val_eq, List.getElem_set_self]
          generalize rob.val[j.val] = E at *
          rcases E with ⟨st, cy, dp, rg, un⟩
          cases st <;> cases ok <;> simp_all [robEntry, cycEntry, robState] <;> scalar_tac
        · cases ok <;> simp [robEntry]
      · step*
        all_goals try (simp_all; done)
        refine cyc_step_list rob.val j.val hlt _ _ _ _ _
          (by rw [r_post, index_mut_back1_post, alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq,
            j1_post]) ?_ ?_
        · rw [re2_post]
          simp only [alloc.vec.Vec.set_val_eq, List.getElem_set_self]
          generalize rob.val[j.val] = E at *
          rcases E with ⟨st, cy, dp, rg, un⟩
          cases st <;> cases ok <;> simp_all [robEntry, cycEntry, robState] <;> scalar_tac
        · cases ok <;> simp [robEntry]
    · step*
      all_goals try (simp_all; done)
      refine cyc_step_list rob.val j.val hlt _ _ _ _ _
        (by rw [r_post, index_mut_back1_post, alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq,
          j1_post]) ?_ ?_
      · rw [re2_post]
        simp only [alloc.vec.Vec.set_val_eq, List.getElem_set_self]
        generalize rob.val[j.val] = E at *
        rcases E with ⟨st, cy, dp, rg, un⟩
        cases st <;> cases ok <;> simp_all [robEntry, cycEntry, robState] <;> scalar_tac
      · cases ok <;> simp [robEntry]
  · have : j.val = rob.length := by scalar_tac
    simp_all [Spec.Pvm.Gas.retiredPrefix_nil]
termination_by rob.length - j.val
decreasing_by all_goals (have : (1#usize).val = 1 := rfl; scalar_tac)

open Spec.Pvm.Gas (freedFold) in
@[step] theorem freed_units_spec (x : gas.SimState)
    (hfit : ∀ f : PVM.UnitField, f.get (freedFold (x.rob.val.map robEntry) PVM.Units.zero) ≤ U64.max) :
    gas.freed_units x ⦃ r => units r = freedFold (x.rob.val.map robEntry) PVM.Units.zero ⦄ := by
  unfold gas.freed_units gas.units_zero
  have hz : units ⟨0#u64, 0#u64, 0#u64, 0#u64, 0#u64⟩ = PVM.Units.zero := by
    simp [units, Spec.Pvm.Gas.units_zero]
  step with freed_units_loop_spec x ⟨0#u64, 0#u64, 0#u64, 0#u64, 0#u64⟩ 0#usize (by simp)
    (by simpa [hz] using hfit)
  simp_all

open Spec.Pvm.Gas (cycEntry) in
@[step] theorem cycle_entries_spec (rob : alloc.vec.Vec gas.RobEntry) :
    gas.cycle_entries rob ⦃ r => r.val.map robEntry =
      List.zipWith cycEntry (rob.val.map robEntry) (PVM.Sim.retiredPrefix (rob.val.map robEntry) true) ⦄ := by
  unfold gas.cycle_entries
  step with cycle_entries_loop_spec rob true 0#usize (by simp)
  simp_all

open Spec.Pvm.Gas (freedFold) in
/-- $\mathfrak{X}'''$: the Rust `cycle_step x` is jam-lean's `Sim.cycleStep`, when the cycle counter
    and the units (available plus freed) fit a `u64`. -/
@[step] theorem cycle_step_spec (x : gas.SimState) (hc : x.cycle.val < U64.max)
    (hu : ∀ f : PVM.UnitField,
      f.get ((simState x).units + freedFold (simState x).rob PVM.Units.zero) ≤ U64.max) :
    gas.cycle_step x ⦃ y => simState y = PVM.Sim.cycleStep (simState x) ⦄ := by
  unfold gas.cycle_step
  have hfit : ∀ f : PVM.UnitField, f.get (freedFold (x.rob.val.map robEntry) PVM.Units.zero) ≤ U64.max :=
    fun f => by have := hu f; simp only [PVM.UnitField.get_add] at this; simp only [simState] at this; omega
  step with freed_units_spec x hfit
  step with cycle_entries_spec
  step
  have h1 := hu .alu; have h2 := hu .load; have h3 := hu .store; have h4 := hu .mul
  have h5 := hu .div
  simp only [PVM.UnitField.get_add, Spec.Pvm.Gas.get_alu, Spec.Pvm.Gas.get_load,
    Spec.Pvm.Gas.get_store, Spec.Pvm.Gas.get_mul, Spec.Pvm.Gas.get_div, simState] at h1 h2 h3 h4 h5
  rw [← freed_post] at h1 h2 h3 h4 h5
  simp only [units] at h1 h2 h3 h4 h5
  step with units_add_spec
  rw [Spec.Pvm.Gas.cycleStep_eq']
  simp only [simState, PVM.SimState.mk.injEq]
  simp_all

/-! ## One transition -/

open Spec.Pvm.Gas (freedFold afterDecode) in
@[step] theorem after_decode_spec (x : gas.SimState) (l : Usize)
    (hl : l.val = PVM.Sim.live (simState x)) (hc : x.cycle.val < U64.max)
    (hu : ∀ f : PVM.UnitField,
      f.get ((simState x).units + freedFold (simState x).rob PVM.Units.zero) ≤ U64.max) :
    gas.after_decode x l ⦃ s => step s = afterDecode (simState x) ⦄ := by
  unfold gas.after_decode afterDecode
  step with ready_to_start_spec
  have hpc : (simState x).pc.isNone = x.pc.isNone := by simp [simState]
  rcases ho : PVM.Sim.readyToStart (simState x) with _ | n
  · rw [ho] at o_post
    have : o = none := by cases o <;> simp_all
    subst this
    simp only []
    by_cases hstop : x.pc.isNone = true ∧ l.val = 0
    · have hl0 : l = 0#usize := UScalar.eq_of_val_eq (by simp [hstop.2])
      have hs : ((simState x).pc.isNone = true ∧ PVM.Sim.live (simState x) = 0) :=
        ⟨by rw [hpc]; exact hstop.1, by rw [← hl]; exact hstop.2⟩
      simp only [hstop.1, hl0, if_true, WP.spec_ok, step, hs, and_self]
    · have hs : ¬((simState x).pc.isNone = true ∧ PVM.Sim.live (simState x) = 0) :=
        fun h => hstop ⟨by rw [← hpc]; exact h.1, by rw [hl]; exact h.2⟩
      simp only [hs, if_false]
      by_cases hp : x.pc.isNone = true
      · have hl0 : ¬ l = 0#usize := fun h => hstop ⟨hp, by simp [h]⟩
        simp only [core.option.Option.is_none, hp, hl0, if_true, if_false]
        step*
        simp [step, *]
      · simp only [core.option.Option.is_none, hp, if_false]
        step*
        simp [step, *]
  · rw [ho] at o_post
    rcases o with _ | m
    · simp at o_post
    · simp only [Option.map_some, Option.some.injEq] at o_post
      simp only []
      by_cases hss : x.start_slots > 0#u64
      · have hss' : 0 < (simState x).startSlots := by simp [simState]; scalar_tac
        simp only [hss, hss', if_true]
        have hm : m.val < x.rob.length := by
          have := n.isLt; simp [simState] at this; rw [o_post]; simpa using this
        step with start_step_spec x m hm
        simp only [step, Sum.inl.injEq]
        rw [ss_post]
        congr 1
        exact Fin.ext o_post
      · have hss' : ¬ 0 < (simState x).startSlots := by simp [simState]; scalar_tac
        simp only [hss, hss', if_false]
        by_cases hstop : x.pc.isNone = true ∧ l.val = 0
        · have hl0 : l = 0#usize := UScalar.eq_of_val_eq (by simp [hstop.2])
          have hs : ((simState x).pc.isNone = true ∧ PVM.Sim.live (simState x) = 0) :=
            ⟨by rw [hpc]; exact hstop.1, by rw [← hl]; exact hstop.2⟩
          simp only [hstop.1, hl0, if_true, WP.spec_ok, step, hs, and_self]
        · have hs : ¬((simState x).pc.isNone = true ∧ PVM.Sim.live (simState x) = 0) :=
            fun h => hstop ⟨by rw [← hpc]; exact h.1, by rw [hl]; exact h.2⟩
          simp only [hs, if_false]
          by_cases hp : x.pc.isNone = true
          · have hl0 : ¬ l = 0#usize := fun h => hstop ⟨hp, by simp [h]⟩
            simp only [core.option.Option.is_none, hp, hl0, if_true, if_false]
            step*
            simp [step, *]
          · simp only [core.option.Option.is_none, hp, if_false]
            step*
            simp [step, *]


open Bridge.Pvm (programOf Instr.toLean) in
open Spec.Pvm.Gas (freedFold) in
/-- One transition of $\mathfrak{X}$: the Rust `transition prog x` is jam-lean's `Sim.transition`, when
    the code is shorter than `usize::MAX - 25`, the buffer can grow, the cycle counter can advance
    and the units (available plus freed) fit a `u64`. -/
@[step] theorem transition_spec (prog : program.Program) (x : gas.SimState)
    (hc : prog.code.length + 25 ≤ Usize.max) (hr : x.rob.length < Usize.max)
    (hcyc : x.cycle.val < U64.max)
    (hu : ∀ f : PVM.UnitField,
      f.get ((simState x).units + freedFold (simState x).rob PVM.Units.zero) ≤ U64.max) :
    gas.transition prog x ⦃ o => o.map step = PVM.Sim.transition (programOf prog) (simState x) ⦄ := by
  unfold gas.transition
  step with live_spec
  rw [Spec.Pvm.Gas.transition_eq]
  have hpc : (simState x).pc = x.pc.map (·.val) := rfl
  rcases hx : x.pc with _ | i
  · rw [hpc, hx]
    simp only [Option.map_none]
    step with after_decode_spec x l l_post hcyc hu
    simp_all
  · rw [hpc, hx]
    simp only [Option.map_some]
    step with instr_cost_spec prog i
    split
    · simp only [Option.map_none] at o_post
      rw [← o_post]; simp
    rename_i p
    obtain ⟨ins, c⟩ := p
    simp only [Option.map_some] at o_post
    rw [← o_post]
    simp only [Aeneas.Std.uncurry]
    have hd : (instrCost c).decodeSlots = c.decode_slots.val := rfl
    have hxd : (simState x).decodeSlots = x.decode_slots.val := rfl
    by_cases h1 : c.decode_slots ≤ x.decode_slots
    · by_cases h2 : l < 32#usize
      · have hs : (instrCost c).decodeSlots ≤ (simState x).decodeSlots ∧
            PVM.Sim.live (simState x) < 32 := ⟨by rw [hd, hxd]; scalar_tac, by rw [← l_post]; scalar_tac⟩
        rw [if_pos h1, if_pos h2, if_pos hs]
        step with decode_step_spec prog x i ins c hc hr
        simp_all [step]
      · have hs : ¬((instrCost c).decodeSlots ≤ (simState x).decodeSlots ∧
            PVM.Sim.live (simState x) < 32) := fun h => h2 (by have := h.2; rw [← l_post] at this; scalar_tac)
        rw [if_pos h1, if_neg h2, if_neg hs]
        step with after_decode_spec x l l_post hcyc hu
        simp_all
    · have hs : ¬((instrCost c).decodeSlots ≤ (simState x).decodeSlots ∧
          PVM.Sim.live (simState x) < 32) := fun h => h1 (by have := h.1; rw [hd, hxd] at this; scalar_tac)
      rw [if_neg h1, if_neg hs]
      step with after_decode_spec x l l_post hcyc hu
      simp_all

/-! ## $\mathfrak{X}$ with fuel -/

open Bridge.Pvm (programOf) in
/-- The loop of `run` (`run_loop`), over the program's fields: as `run_spec`. -/
theorem run_loop_loop_spec (prog : program.Program) (s : Nat) (fuel : U64) (x : gas.SimState)
    (hI : PVM.Sim.Inv (programOf prog) s (simState x)) (hc : prog.code.length + 25 ≤ Usize.max)
    (hcyc : x.cycle.val + fuel.val ≤ U64.max) (hr : x.rob.length + fuel.val ≤ Usize.max) :
    gas.run_loop_loop prog.code prog.mask prog.jump_table fuel x ⦃ o =>
      o.map simState = PVM.Sim.run (programOf prog) fuel.val (simState x) ⦄ := by
  unfold gas.run_loop_loop
  split
  · rename_i h0
    have hf : fuel.val ≠ 0 := by scalar_tac
    obtain ⟨k, hk⟩ : ∃ k, fuel.val = k + 1 := ⟨fuel.val - 1, by omega⟩
    rw [hk, Spec.Pvm.Gas.run_succ]
    have hu : ∀ f : PVM.UnitField, f.get ((simState x).units +
        Spec.Pvm.Gas.freedFold (simState x).rob PVM.Units.zero) ≤ U64.max := fun f =>
      (Spec.Pvm.Gas.Inv.units_freed hI f).trans ((Spec.Pvm.Gas.units_initial_le f).trans (by scalar_tac))
    have h1 : x.rob.length < Usize.max := by omega
    have h2 : x.cycle.val < U64.max := by omega
    unfold gas.transition_by_value
    step with transition_spec prog x hc h1 h2 hu
    rcases o with _ | (y | y)
    · simp only [Option.map_none] at o_post
      rw [← o_post]; simp
    · simp only [Option.map_some, step] at o_post
      rw [← o_post]
      simp only []
      have hI' := Spec.Pvm.Gas.transition_inv hI o_post.symm
      have hb := Spec.Pvm.Gas.transition_bounds o_post.symm
      have hy1 : y.cycle.val ≤ x.cycle.val + 1 := by simpa [simState] using hb.1
      have hy2 : y.rob.length ≤ x.rob.length + 1 := by simpa [simState] using hb.2
      step
      have hi : fuel1.val = k := by scalar_tac
      rw [← hi]
      exact run_loop_loop_spec prog s fuel1 y hI' hc (by omega) (by omega)
    · simp only [Option.map_some, step] at o_post
      rw [← o_post]
      simp
  · rename_i h0
    have h0' : fuel.val = 0 := by scalar_tac
    simp [h0', Spec.Pvm.Gas.run_zero]
termination_by fuel.val
decreasing_by scalar_tac

open Bridge.Pvm (programOf) in
/-- $\mathfrak{X}$ with at most `fuel` transitions, from a state satisfying jam-lean's invariant: the
    Rust `run prog fuel x` is jam-lean's `Sim.run`, when the code is shorter than
    `usize::MAX - 25` and the cycle counter and buffer length can grow by `fuel`. -/
theorem run_spec (prog : program.Program) (s : Nat) (fuel : U64) (x : gas.SimState)
    (hI : PVM.Sim.Inv (programOf prog) s (simState x)) (hc : prog.code.length + 25 ≤ Usize.max)
    (hcyc : x.cycle.val + fuel.val ≤ U64.max) (hr : x.rob.length + fuel.val ≤ Usize.max) :
    gas.run prog fuel x ⦃ o => o.map simState = PVM.Sim.run (programOf prog) fuel.val (simState x) ⦄ := by
  unfold gas.run gas.run_loop
  exact run_loop_loop_spec prog s fuel x hI hc hcyc hr

/-! ## The block cost -/

open Bridge.Pvm (programOf) in
/-- The fuel: the Rust `sim_fuel prog i` is jam-lean's `Sim.fuel`, when `256 · (|c| + 2)` fits a
    `usize`. -/
@[step] theorem sim_fuel_spec (prog : program.Program) (i : Usize)
    (hlen : 256 * (prog.code.length + 2) ≤ Usize.max) :
    gas.sim_fuel prog i ⦃ r => r.val = PVM.Sim.fuel (programOf prog) i.val ⦄ := by
  unfold gas.sim_fuel
  have hum : Usize.max < 2 ^ 64 := Bridge.Pvm.usize_max_lt
  have hcl : prog.code.val.length ≤ Usize.max := prog.code.length_ineq
  have hiu : i.val ≤ Usize.max := by scalar_tac
  have h64 : UScalarTy.U64.numBits = 64 := rfl
  have hc1 : (UScalar.cast UScalarTy.U64 prog.code.len).val = prog.code.val.length := by
    rw [UScalar.cast_val_eq, Slice.len_val, h64]
    exact Nat.mod_eq_of_lt (by omega)
  have hc2 : (UScalar.cast UScalarTy.U64 i).val = i.val := by
    rw [UScalar.cast_val_eq, h64]
    exact Nat.mod_eq_of_lt (by omega)
  have hlen' : 256 * (prog.code.val.length + 2) ≤ Usize.max := hlen
  have hU : U64.max = 2 ^ 64 - 1 := by scalar_tac
  step*
  all_goals
    have hi4 : i4.val = prog.code.val.length - i.val := by rw [i4_post, i2_post, i3_post, hc1, hc2]
  · have : (2#u64).val = 2 := rfl
    omega
  · have : (256#u64).val = 256 := rfl
    rw [this, i5_post]; omega
  · rw [Spec.Pvm.Gas.fuel_eq, r_post, i5_post, hi4]
    simp

open Bridge.Pvm (programOf) in
/-- $\varrho^\Delta$ (GP eq. (A.54)): the Rust `block_cost_opt prog i` returns without panicking and
    equals jam-lean's `Program.blockCost?`, for every index `i`, when `256 · (|c| + 2)` fits a
    `usize`. -/
theorem block_cost_opt_spec (prog : program.Program) (i : Usize)
    (hlen : 256 * (prog.code.length + 2) ≤ Usize.max) :
    gas.block_cost_opt prog i ⦃ o => o.map (·.val) = (programOf prog).blockCost? i.val ⦄ := by
  unfold gas.block_cost_opt
  have hum : Usize.max < 2 ^ 64 := Bridge.Pvm.usize_max_lt
  have hU : U64.max = 2 ^ 64 - 1 := by scalar_tac
  have hlen' : 256 * (prog.code.val.length + 2) ≤ Usize.max := hlen
  step with sim_fuel_spec prog i hlen
  step with sim_init_spec
  have hf : i1.val ≤ 256 * (prog.code.val.length + 2) := by
    rw [i1_post, Spec.Pvm.Gas.fuel_eq]; simp
  have hI : PVM.Sim.Inv (programOf prog) i.val (simState ss) := by
    rw [ss_post]; exact Spec.Pvm.Gas.inv_init _ _
  have h0 : ss.cycle.val = 0 ∧ ss.rob.length = 0 := by
    have := congrArg PVM.SimState.cycle ss_post
    have h2 := congrArg (fun y => y.rob.length) ss_post
    simp [simState, Spec.Pvm.Gas.init_eq] at this h2
    exact ⟨this, by simp [h2]⟩
  step with run_spec prog i.val i1 ss hI (by omega) (by omega) (by omega)
  rw [Spec.Pvm.Gas.blockCost?_eq, ← i1_post, ← ss_post, ← o_post]
  rcases o with _ | x
  · simp
  · simp only [Option.map_some]
    step*
    all_goals simp_all [simState]
    all_goals omega

open Bridge.Pvm (programOf) in
/-- The block cost charged by $\Psi$'s gas stage: the Rust `block_cost prog i` returns without
    panicking and equals jam-lean's `Program.blockCost`, for every index `i`, when
    `256 · (|c| + 2)` fits a `usize`. -/
theorem block_cost_spec (prog : program.Program) (i : Usize)
    (hlen : 256 * (prog.code.length + 2) ≤ Usize.max) :
    gas.block_cost prog i ⦃ r => r.val = (programOf prog).blockCost i.val ⦄ := by
  unfold gas.block_cost
  step with block_cost_opt_spec prog i hlen
  rw [Spec.Pvm.Gas.blockCost_eq, ← o_post]
  rcases o with _ | c <;> simp

/-- The hypothesis of `block_cost_spec` is satisfiable on every platform: it holds for every
    program of at most $2^{23}$ octets of code (`usize` has at least 32 bits). -/
theorem hlen_of_small (prog : program.Program) (h : prog.code.length ≤ 2 ^ 23) :
    256 * (prog.code.length + 2) ≤ Usize.max := by
  have : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  omega

/-- The hypothesis of `block_cost_spec` follows from deblob's bound on the code,
    $|\mathbf{c}| \le Z_C = 2^{25}$, on a platform where `usize` exceeds 32 bits (`h64`, the shared platform
    fact; then `usize` has 64 bits). -/
theorem hlen_of_deblob (prog : program.Program) (h : prog.code.length ≤ 2 ^ 25)
    (h64 : 2 ^ 32 < Usize.max) : 256 * (prog.code.length + 2) ≤ Usize.max := by
  have hm : Usize.max = 2 ^ System.Platform.numBits - 1 := by scalar_tac
  rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] at hm <;> omega

end Refines.JamPvm.Gas
