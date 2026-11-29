import Generated.JamPvm.Funs
import PVM.CostExpr
import PVM.Gas

/-! # Bridges for `crates/jam-pvm/src/gas.rs`

Each bridge maps a Rust gas type to jam-lean's, field by field (logic-free and lossless), and is
proved injective. -/

open Aeneas Aeneas.Std

namespace Bridge.Pvm.Gas

/-- A cost-table cell as jam-lean's `PVM.CostExpr`. -/
def costExpr : jam_pvm.gas.CostExpr → PVM.CostExpr
  | .Const n => .const n.val
  | .Overlap a b => .overlap a.val b.val
  | .OverlapShift a b => .overlapShift a.val b.val
  | .Memory => .memory
  | .Branch => .branch

theorem u64_val_inj {a b : U64} : a.val = b.val ↔ a = b :=
  ⟨UScalar.eq_of_val_eq, fun h => h ▸ rfl⟩

theorem costExpr_injective : Function.Injective costExpr := by
  intro x y h
  cases x <;> cases y <;> simp_all [costExpr, u64_val_inj]

/-- A cost-table row as jam-lean's `PVM.CostRow`. -/
def costRow (r : jam_pvm.gas.CostRow) : PVM.CostRow :=
  ⟨costExpr r.cycles, costExpr r.decode_slots, costExpr r.alu, costExpr r.load, costExpr r.store,
    costExpr r.mul, costExpr r.div⟩

theorem costRow_injective : Function.Injective costRow := by
  rintro ⟨a1, a2, a3, a4, a5, a6, a7⟩ ⟨b1, b2, b3, b4, b5, b6, b7⟩ h
  simp only [costRow, PVM.CostRow.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  simp only [costExpr_injective h1, costExpr_injective h2, costExpr_injective h3,
    costExpr_injective h4, costExpr_injective h5, costExpr_injective h6, costExpr_injective h7]

/-- A register set held as a `u16` bit mask, as jam-lean's `PVM.RegSet` (its `bits`). -/
def regSet (b : U16) : PVM.RegSet := ⟨b.val⟩

theorem regSet_injective : Function.Injective regSet := by
  intro a b h
  simp only [regSet, PVM.RegSet.mk.injEq] at h
  exact UScalar.eq_of_val_eq h

/-- Execution-unit counts as jam-lean's `PVM.Units`. -/
def units (u : jam_pvm.gas.Units) : PVM.Units :=
  ⟨u.alu.val, u.load.val, u.store.val, u.mul.val, u.div.val⟩

theorem units_injective : Function.Injective units := by
  rintro ⟨a1, a2, a3, a4, a5⟩ ⟨b1, b2, b3, b4, b5⟩ h
  simp only [units, PVM.Units.mk.injEq, u64_val_inj] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- A reorder-buffer entry state as jam-lean's `PVM.RobState`. -/
def robState : jam_pvm.gas.RobState → PVM.RobState
  | .Dec => .dec
  | .Wait => .wait
  | .Exe => .exe
  | .Fin => .fin
  | .Empty => .none

theorem robState_injective : Function.Injective robState := by
  intro a b h; cases a <;> cases b <;> first | rfl | cases h

/-- A reorder-buffer entry as jam-lean's `PVM.RobEntry` (dependency indices as `Nat`s). -/
def robEntry (e : jam_pvm.gas.RobEntry) : PVM.RobEntry :=
  ⟨robState e.state, e.cycles.val, e.deps.val.map (·.val), regSet e.regs, units e.units⟩

theorem robEntry_injective : Function.Injective robEntry := by
  rintro ⟨s1, c1, d1, r1, u1⟩ ⟨s2, c2, d2, r2, u2⟩ h
  simp only [robEntry, PVM.RobEntry.mk.injEq] at h
  obtain ⟨hs, hc, hd, hr, hu⟩ := h
  have hd' : d1 = d2 := by
    cases d1; cases d2
    congr 1
    apply (Slice.eq_iff _ _).mpr
    apply List.map_injective_iff.mpr (fun a b h => UScalar.eq_of_val_eq h) hd
  rw [robState_injective hs, u64_val_inj.mp hc, hd', regSet_injective hr, units_injective hu]

/-- A simulation state as jam-lean's `PVM.SimState`. -/
def simState (x : jam_pvm.gas.SimState) : PVM.SimState :=
  ⟨x.pc.map (·.val), x.cycle.val, x.decode_slots.val, x.start_slots.val, units x.units,
    x.rob.val.map robEntry⟩

theorem simState_injective : Function.Injective simState := by
  rintro ⟨p1, c1, d1, s1, u1, r1⟩ ⟨p2, c2, d2, s2, u2, r2⟩ h
  simp only [simState, PVM.SimState.mk.injEq] at h
  obtain ⟨hp, hc, hd, hs, hu, hr⟩ := h
  have hp' : p1 = p2 :=
    Option.map_injective (fun a b h => UScalar.eq_of_val_eq h) hp
  have hr' : r1 = r2 := by
    cases r1; cases r2
    congr 1
    apply (Slice.eq_iff _ _).mpr
    exact List.map_injective_iff.mpr robEntry_injective hr
  rw [hp', u64_val_inj.mp hc, u64_val_inj.mp hd, u64_val_inj.mp hs, units_injective hu, hr']

/-- An evaluated instruction cost as jam-lean's `PVM.InstrCost`. -/
def instrCost (c : jam_pvm.gas.InstrCost) : PVM.InstrCost :=
  ⟨c.cycles.val, c.decode_slots.val, units c.units⟩

theorem instrCost_injective : Function.Injective instrCost := by
  rintro ⟨c1, d1, u1⟩ ⟨c2, d2, u2⟩ h
  simp only [instrCost, PVM.InstrCost.mk.injEq, u64_val_inj] at h
  obtain ⟨rfl, rfl, h3⟩ := h
  rw [units_injective h3]

/-- A transition's outcome as jam-lean's `SimState ⊕ SimState` (`Continue` is `inl`, `Done` is `inr`). -/
def step : jam_pvm.gas.Step → PVM.SimState ⊕ PVM.SimState
  | .Continue x => .inl (simState x)
  | .Done x => .inr (simState x)

theorem step_injective : Function.Injective step := by
  intro a b h
  cases a <;> cases b <;> simp only [step, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h <;>
    rw [simState_injective h]

end Bridge.Pvm.Gas
