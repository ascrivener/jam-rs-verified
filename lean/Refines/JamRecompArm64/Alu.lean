import Generated.JamRecompArm64.Funs

/-!
# The ALU templates' Rust (`templates/alu.rs`): `body` always succeeds, with a bounded length

`body_ok`: for every instruction, `templates.alu.body ins = ok v` with at most 40 instructions.
The combinator `AppendsLe k f` says `f` appends at most `k` instructions to any not-too-long vector.
-/

namespace Refines.JamRecompArm64.Alu

open Aeneas Aeneas.Std Result jam_recomp_arm64

abbrev V := alloc.vec.Vec encode.Inst

/-- `f out` succeeds and appends at least one and at most `k` instructions, whenever `out` has
    room. -/
def AppendsLe (k : Nat) (f : V → Result V) : Prop :=
  ∀ out : V, out.length + k ≤ 2 ^ 16 →
    ∃ v, f out = ok v ∧ out.length < v.length ∧ v.length ≤ out.length + k

theorem AppendsLe.mono {a b : Nat} {f : V → Result V} (h : a ≤ b) (hf : AppendsLe a f) :
    AppendsLe b f := by
  intro out ho
  obtain ⟨v, hv, h1, h2⟩ := hf out (by omega)
  exact ⟨v, hv, h1, by omega⟩

theorem AppendsLe.seq {a b : Nat} {f g : V → Result V} (hf : AppendsLe a f) (hg : AppendsLe b g) :
    AppendsLe (a + b) (fun out => f out >>= g) := by
  intro out ho
  obtain ⟨v, hv, h1, h2⟩ := hf out (by omega)
  obtain ⟨w, hw, h3, h4⟩ := hg v (by omega)
  exact ⟨w, by simp [hv, hw], by omega, by omega⟩

theorem spec_eq_ok' {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) :
    ∃ v, m = ok v ∧ p v := by
  cases m using Result.cases with
  | ret r => exact ⟨r, rfl, (WP.spec_ok r).mp h⟩
  | vis i k => exact ((WP.spec_vis i k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

theorem AppendsLe.push (x : encode.Inst) : AppendsLe 1 (fun out => alloc.vec.Vec.push out x) := by
  intro out ho
  obtain ⟨v, hv, hl⟩ := spec_eq_ok' (alloc.vec.Vec.push_spec out x (by
    simp only [alloc.vec.Vec.length] at ho; scalar_tac))
  refine ⟨v, hv, ?_, ?_⟩ <;> simp [alloc.vec.Vec.length, hl]

theorem push_le {k : Nat} (x : encode.Inst) (hk : 1 ≤ k) :
    AppendsLe k (fun out => alloc.vec.Vec.push out x) :=
  (AppendsLe.push x).mono hk

theorem push_then {k : Nat} (x : encode.Inst) {g : V → Result V} (hg : AppendsLe (k - 1) g)
    (hk : 1 ≤ k) : AppendsLe k (fun out => alloc.vec.Vec.push out x >>= g) := by
  have := (AppendsLe.push x).seq hg
  exact this.mono (by omega)

theorem call_then {a k : Nat} {f g : V → Result V} (hf : AppendsLe a f) (hg : AppendsLe (k - a) g)
    (hk : a ≤ k) : AppendsLe k (fun out => f out >>= g) :=
  (hf.seq hg).mono (by omega)

/-- The pure instruction builders of `alu.rs`. -/
theorem builders :
    (∀ sf sub sfl rd rn rm, templates.alu.add_reg sf sub sfl rd rn rm =
      ok (encode.Inst.AddSubReg sf sub sfl encode.AddShift.Lsl rm encode.Imm6.ZERO rn rd)) ∧
    (∀ rn rm, templates.alu.cmp rn rm =
      ok (encode.Inst.AddSubReg encode.Sf.X true true encode.AddShift.Lsl rm encode.Imm6.ZERO rn
        templates.alu.ZR)) := ⟨fun _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩

macro "appends0" : tactic => `(tactic| (
  simp only [templates.alu.add_reg, templates.alu.cmp, templates.alu.movw, templates.alu.shiftv,
    templates.alu.logic, templates.alu.mul_add, templates.alu.csel, bind_ok]
  repeat (first
    | decide
    | refine push_le _ ?_
    | refine push_then _ ?_ ?_)))

theorem sext32_tail_le (rd : encode.Gpr) : AppendsLe 3 (fun out => templates.alu.sext32_tail out rd) := by
  unfold templates.alu.sext32_tail
  appends0

theorem mov_const_le (rd : encode.Gpr) (x : Std.U64) :
    AppendsLe 4 (fun out => templates.alu.mov_const out rd x) := by
  unfold templates.alu.mov_const
  have hs : ∀ k : Std.I32, 0 ≤ k.val → k.val < 64 → ∃ y, x >>> k = ok y := fun k h0 h1 => by
    obtain ⟨y, hy, -⟩ := spec_eq_ok' (U64.ShiftRight_IScalar_spec x k h0 h1); exact ⟨y, hy⟩
  obtain ⟨y1, h1⟩ := hs 16#i32 (by decide) (by decide)
  obtain ⟨y2, h2⟩ := hs 32#i32 (by decide) (by decide)
  obtain ⟨y3, h3⟩ := hs 48#i32 (by decide) (by decide)
  simp only [h1, h2, h3, lift, bind_ok]
  appends0

macro "appends1" : tactic => `(tactic| (
  simp only [templates.alu.add_reg, templates.alu.cmp, templates.alu.movw, templates.alu.shiftv,
    templates.alu.logic, templates.alu.mul_add, templates.alu.csel, bind_ok]
  repeat (first
    | decide
    | refine call_then (sext32_tail_le _) ?_ ?_
    | refine call_then (mov_const_le _ _) ?_ ?_
    | refine (sext32_tail_le _).mono ?_
    | refine push_le _ ?_
    | refine push_then _ ?_ ?_)))

theorem div32_le (sg : Bool) (ra rb rd : encode.Gpr) :
    AppendsLe 6 (fun out => templates.alu.div32 out sg ra rb rd) := by
  unfold templates.alu.div32; appends1

theorem rem32_le (sg : Bool) (ra rb rd : encode.Gpr) :
    AppendsLe 5 (fun out => templates.alu.rem32 out sg ra rb rd) := by
  unfold templates.alu.rem32; appends1

theorem popcount_x13_le (rd : encode.Gpr) :
    AppendsLe 32 (fun out => templates.alu.popcount_x13 out rd) := by
  unfold templates.alu.popcount_x13; appends1

macro "appends" : tactic => `(tactic| (
  simp only [templates.alu.add_reg, templates.alu.cmp, templates.alu.movw, templates.alu.shiftv,
    templates.alu.logic, templates.alu.mul_add, templates.alu.csel, bind_ok]
  repeat (first
    | decide
    | refine call_then (sext32_tail_le _) ?_ ?_
    | refine call_then (mov_const_le _ _) ?_ ?_
    | refine (sext32_tail_le _).mono ?_
    | refine (popcount_x13_le _).mono ?_
    | refine (div32_le _ _ _ _).mono ?_
    | refine (rem32_le _ _ _ _).mono ?_
    | refine push_le _ ?_
    | refine push_then _ ?_ ?_)))

theorem body3_le (op : jam_pvm.instr.ThreeRegOp) (ra rb rd : encode.Gpr) :
    AppendsLe 6 (fun out => templates.alu.body3 out op ra rb rd) := by
  unfold templates.alu.body3; cases op <;> appends

theorem body2_le (op : jam_pvm.instr.TwoRegOp) (rd ra : encode.Gpr) :
    AppendsLe 35 (fun out => templates.alu.body2 out op rd ra) := by
  unfold templates.alu.body2; cases op <;> appends

theorem gpr_ok (r : jam_pvm.instr.Reg) : ∃ g, templates.alu.gpr r = ok g := by
  cases r <;> simp [templates.alu.gpr]

theorem imm_map_ok (op : jam_pvm.instr.TwoRegImmOp) : ∃ o, templates.alu.imm_map op = ok o := by
  cases op <;> simp [templates.alu.imm_map]

/-- `templates.alu.body` always succeeds, with between 1 and 40 instructions. -/
theorem body_ok (ins : jam_pvm.instr.Instr) :
    ∃ v, templates.alu.body ins = ok v ∧ 1 ≤ v.length ∧ v.length ≤ 40 := by
  have e0 : (alloc.vec.Vec.new encode.Inst).length = 0 := rfl
  unfold templates.alu.body
  cases ins with
  | ThreeReg op a b d =>
    obtain ⟨ga, ha⟩ := gpr_ok a; obtain ⟨gb, hb⟩ := gpr_ok b; obtain ⟨gd, hd⟩ := gpr_ok d
    obtain ⟨v, hv, h1, h2⟩ := body3_le op ga gb gd (alloc.vec.Vec.new _) (by rw [e0]; decide)
    exact ⟨v, by simp [ha, hb, hd, hv], by omega, by omega⟩
  | TwoReg op d a =>
    obtain ⟨ga, ha⟩ := gpr_ok a; obtain ⟨gd, hd⟩ := gpr_ok d
    obtain ⟨v, hv, h1, h2⟩ := body2_le op gd ga (alloc.vec.Vec.new _) (by rw [e0]; decide)
    exact ⟨v, by simp [ha, hd, hv], by omega, by omega⟩
  | TwoRegImm op a b x =>
    obtain ⟨ga, ha⟩ := gpr_ok a; obtain ⟨gb, hb⟩ := gpr_ok b
    obtain ⟨o, ho⟩ := imm_map_ok op
    obtain ⟨u, hu, -, h1⟩ := mov_const_le templates.alu.S1 x (alloc.vec.Vec.new _) (by rw [e0]; decide)
    simp only [ho, ha, hb, hu, bind_ok]
    rcases o with _ | ⟨op3, sw⟩
    · obtain ⟨v, hv, h1, h2⟩ := push_le encode.Inst.Nop (k := 1) (by decide) (alloc.vec.Vec.new _)
        (by rw [e0]; decide)
      exact ⟨v, by simpa using hv, by omega, by omega⟩
    · cases sw
      · obtain ⟨v, hv, h3, h2⟩ := body3_le op3 gb templates.alu.S1 ga u (by omega)
        exact ⟨v, by simp [hv], by omega, by omega⟩
      · obtain ⟨v, hv, h3, h2⟩ := body3_le op3 templates.alu.S1 gb ga u (by omega)
        exact ⟨v, by simp [hv], by omega, by omega⟩
  | RegImm op a x =>
    obtain ⟨ga, ha⟩ := gpr_ok a
    obtain ⟨u, hu, h1, h2⟩ := mov_const_le ga x (alloc.vec.Vec.new _) (by rw [e0]; decide)
    obtain ⟨w, hw, h3, h4⟩ := push_le encode.Inst.Nop (k := 1) (by decide) (alloc.vec.Vec.new _)
      (by rw [e0]; decide)
    by_cases hop : op = .LoadImm
    · subst hop; exact ⟨u, by simp [ha, hu], by omega, by omega⟩
    · refine ⟨w, ?_, by omega, by omega⟩
      simp only at hw
      cases op <;> simp_all
  | RegExtImm op a x =>
    obtain ⟨ga, ha⟩ := gpr_ok a
    obtain ⟨u, hu, h1, h2⟩ := mov_const_le ga x (alloc.vec.Vec.new _) (by rw [e0]; decide)
    cases op
    exact ⟨u, by simp [ha, hu], by omega, by omega⟩
  | _ =>
    obtain ⟨w, hw, h3, h4⟩ := push_le encode.Inst.Nop (k := 1) (by decide) (alloc.vec.Vec.new _)
      (by rw [e0]; decide)
    exact ⟨w, by simpa using hw, by omega, by omega⟩

end Refines.JamRecompArm64.Alu
