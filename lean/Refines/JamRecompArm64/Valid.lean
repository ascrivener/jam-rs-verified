import Refines.JamRecompArm64.Assemble

/-! # `LayoutSpec` for a program that passes 𝔳_blob -/

namespace Refines.JamRecompArm64.Lay

open Aeneas Aeneas.Std Result WP jam_recomp_arm64 Bridge.Pvm Bridge.Recomp RecompilerCore

/-- The no-charge entry table. -/
noncomputable def ELof (prog : jam_pvm.program.Program) (near : Bool) : List Nat :=
  (List.range prog.code.length).map (entL prog near tStart panicOff)

/-- Where the charge sequences start. -/
noncomputable def TTof (prog : jam_pvm.program.Program) (near : Bool) : Nat :=
  offL prog near tStart prog.code.length

/-- The charging entry table. -/
noncomputable def ECof (prog : jam_pvm.program.Program) (near : Bool) : List Nat :=
  (List.range prog.code.length).map (entC prog (TTof prog near) (chSize near) panicOff)

/-- The facts the layout pass establishes, on a 64-bit target. -/
structure LayOK (prog : jam_pvm.program.Program) (lay : compile.Layout) (near : Bool) : Prop where
  hl : lay.entry_l.val.map (·.val) = ELof prog near
  hc : lay.entry_c.val.map (·.val) = ECof prog near
  hU : Usize.max = 2 ^ 64 - 1
  hn : prog.code.length ≤ 2 ^ 25

variable {prog : jam_pvm.program.Program} {lay : compile.Layout} {near : Bool}

theorem LayOK.hlen (_h : LayOK prog lay near) : (ELof prog near).length = (ECof prog near).length := by
  simp [ELof, ECof]

theorem LayOK.hEL (_h : LayOK prog lay near) : (ELof prog near).length = prog.code.length := by
  simp [ELof]

theorem LayOK.TB_len (h : LayOK prog lay near) (stubs : module.StubOffsets) {j : Nat}
    (hj : j < prog.code.length) : 4 * (TB prog lay near stubs j).val.length = stepL prog near j :=
  Lay.TB_len prog lay _ _ h.hl h.hc h.hlen h.hEL h.hU h.hn near stubs j hj

theorem LayOK.CB_len (h : LayOK prog lay near) (stubs : module.StubOffsets) {j : Nat}
    (hj : j < prog.code.length) : 4 * (CB prog lay near stubs j).val.length =
      (if (programOf prog).vInst j then chSize near else 0) :=
  Lay.CB_len prog lay _ _ h.hl h.hc h.hlen h.hEL h.hU h.hn near stubs j hj

theorem LayOK.tpre_len (h : LayOK prog lay near) (stubs : module.StubOffsets) {j : Nat}
    (hj : j ≤ prog.code.length) :
    ((List.range j).flatMap (fun k => bytesOf (TB prog lay near stubs k))).length =
      offL prog near tStart j - tStart := by
  induction j with
  | zero => simp [offL]
  | succ j ih =>
    have := offL_mono prog near tStart (Nat.le_succ j)
    have h0 := offL_mono prog near tStart (Nat.zero_le j)
    simp only [offL] at h0
    rw [List.range_succ, List.flatMap_append, List.length_append, ih (by omega)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, bytesOf_length,
      h.TB_len stubs (by omega : j < prog.code.length), offL]
    omega

theorem LayOK.cpre_len (h : LayOK prog lay near) (stubs : module.StubOffsets) (T : Nat) {j : Nat}
    (hj : j ≤ prog.code.length) :
    ((List.range j).flatMap (fun k => bytesOf (CB prog lay near stubs k))).length =
      offC prog T (chSize near) j - T := by
  induction j with
  | zero => simp [offC]
  | succ j ih =>
    have hm : T ≤ offC prog T (chSize near) j := by
      have := offC_eq_sum prog T (chSize near) j; omega
    rw [List.range_succ, List.flatMap_append, List.length_append, ih (by omega)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, bytesOf_length,
      h.CB_len stubs (by omega : j < prog.code.length), offC]
    omega


/-! ## Positions in the code -/

theorem offC_mono (prog : jam_pvm.program.Program) (T ch : Nat) {j k : Nat} (h : j ≤ k) :
    offC prog T ch j ≤ offC prog T ch k := by
  induction k with
  | zero => rw [Nat.le_zero.mp h]
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · simp only [offC]; have := ih (by omega); omega
    · exact Nat.le_refl _

/-- All templates, all charge sequences. -/
noncomputable def Tall (prog : jam_pvm.program.Program) (lay : compile.Layout) (near : Bool) :
    List (BitVec 8) :=
  (List.range prog.code.length).flatMap (fun j => bytesOf (TB prog lay near stubsR j))

noncomputable def Call (prog : jam_pvm.program.Program) (lay : compile.Layout) (near : Bool) :
    List (BitVec 8) :=
  (List.range prog.code.length).flatMap (fun j => bytesOf (CB prog lay near stubsR j))

theorem LayOK.tall_len (h : LayOK prog lay near) : (Tall prog lay near).length = TTof prog near - tStart :=
  h.tpre_len stubsR (Nat.le_refl _)

theorem tStart_le_offL (j : Nat) : tStart ≤ offL prog near tStart j := by
  have := offL_mono prog near tStart (Nat.zero_le j); simpa [offL] using this

theorem LayOK.code_len (h : LayOK prog lay near) (Sb : List (BitVec 8)) (hSb : Sb.length = tStart) :
    (Sb ++ Tall prog lay near ++ Call prog lay near).length =
      offC prog (TTof prog near) (chSize near) prog.code.length := by
  have h1 := h.tall_len
  have h2 := h.cpre_len stubsR (TTof prog near) (Nat.le_refl _)
  have h3 := tStart_le_offL (prog := prog) (near := near) prog.code.length
  have h4 : TTof prog near ≤ offC prog (TTof prog near) (chSize near) prog.code.length := by
    have := offC_eq_sum prog (TTof prog near) (chSize near) prog.code.length; omega
  simp only [List.length_append, Tall, Call] at *
  unfold TTof at *
  omega

theorem LayOK.tmpl_at (h : LayOK prog lay near) (Sb : List (BitVec 8)) (hSb : Sb.length = tStart)
    {j : Nat} (hj : j < prog.code.length) :
    offL prog near tStart j + (bytesOf (TB prog lay near stubsR j)).length ≤
      (Sb ++ Tall prog lay near ++ Call prog lay near).length ∧
    (((Sb ++ Tall prog lay near ++ Call prog lay near).drop (offL prog near tStart j)).take
      (bytesOf (TB prog lay near stubsR j)).length) = bytesOf (TB prog lay near stubsR j) := by
  have hp := h.tpre_len stubsR (Nat.le_of_lt hj)
  have hp1 := h.tpre_len stubsR (Nat.succ_le_of_lt hj)
  have h0 := tStart_le_offL (prog := prog) (near := near) j
  have hx : offL prog near tStart j = Sb.length +
      ((List.range j).flatMap (fun k => bytesOf (TB prog lay near stubsR k))).length := by omega
  have hTl : ((List.range j).flatMap (fun k => bytesOf (TB prog lay near stubsR k))).length +
      (bytesOf (TB prog lay near stubsR j)).length ≤ (Tall prog lay near).length := by
    have := h.tall_len
    have hm := offL_mono prog near tStart (Nat.succ_le_of_lt hj)
    rw [List.range_succ, List.flatMap_append] at hp1
    simp only [List.length_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hp1
    unfold TTof at this; omega
  constructor
  · have := h.code_len Sb hSb
    simp only [List.length_append] at *; omega
  · rw [hx, List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
    rw [Nat.add_sub_cancel_left]
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by
      rw [List.length_drop]; omega)]
    exact flatMap_range_drop_take (fun k => bytesOf (TB prog lay near stubsR k)) hj


theorem LayOK.chg_at (h : LayOK prog lay near) (Sb : List (BitVec 8)) (hSb : Sb.length = tStart)
    {j : Nat} (hj : j < prog.code.length) :
    offC prog (TTof prog near) (chSize near) j + (bytesOf (CB prog lay near stubsR j)).length ≤
      (Sb ++ Tall prog lay near ++ Call prog lay near).length ∧
    (((Sb ++ Tall prog lay near ++ Call prog lay near).drop
      (offC prog (TTof prog near) (chSize near) j)).take
      (bytesOf (CB prog lay near stubsR j)).length) = bytesOf (CB prog lay near stubsR j) := by
  have hp := h.cpre_len stubsR (TTof prog near) (Nat.le_of_lt hj)
  have hp1 := h.cpre_len stubsR (TTof prog near) (Nat.succ_le_of_lt hj)
  have hall := h.cpre_len stubsR (TTof prog near) (Nat.le_refl _)
  have h1 := h.tall_len
  have h3 := tStart_le_offL (prog := prog) (near := near) prog.code.length
  have hT0 : TTof prog near ≤ offC prog (TTof prog near) (chSize near) j := by
    have := offC_eq_sum prog (TTof prog near) (chSize near) j; omega
  have hST : (Sb ++ Tall prog lay near).length = TTof prog near := by
    simp only [List.length_append]; unfold TTof at *; omega
  have hx : offC prog (TTof prog near) (chSize near) j = (Sb ++ Tall prog lay near).length +
      ((List.range j).flatMap (fun k => bytesOf (CB prog lay near stubsR k))).length := by omega
  have hCl : ((List.range j).flatMap (fun k => bytesOf (CB prog lay near stubsR k))).length +
      (bytesOf (CB prog lay near stubsR j)).length ≤ (Call prog lay near).length := by
    have hm : offC prog (TTof prog near) (chSize near) (j + 1) ≤
        offC prog (TTof prog near) (chSize near) prog.code.length :=
      offC_mono prog _ _ (Nat.succ_le_of_lt hj)
    have hm2 := offC_mono prog (TTof prog near) (chSize near) (Nat.le_succ j)
    rw [List.range_succ, List.flatMap_append] at hp1
    simp only [List.length_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hp1
    simp only [Call, Nat.succ_eq_add_one] at *; omega
  constructor
  · simp only [List.length_append] at hST ⊢; omega
  · rw [hx, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      Nat.add_sub_cancel_left]
    exact flatMap_range_drop_take (fun k => bytesOf (CB prog lay near stubsR k)) hj

end Refines.JamRecompArm64.Lay
