import PVM.Gas
import PVM.Tables
import PVM.Theorems.GasFuel
import Spec.JamPvm.Gas

/-! # Characterisation of jam-lean's pipeline simulation $\mathfrak{X}$ (GP v0.8.1 §A.9)

The refinement proofs in `Refines/JamPvm/GasSim.lean` use only these lemmas, never jam-lean's
definitions directly. The invariant facts are jam-lean's own theorems
(`PVM.Theorems.GasFuel`), restated here. -/

namespace Spec.Pvm.Gas

open PVM PVM.Sim

/-! ## Opcodes and register sets -/

theorem moveRegOpcode_eq : moveRegOpcode = 100 := rfl

theorem union_bits (s t : RegSet) : (s.union t).bits = s.bits ||| t.bits := rfl
theorem diff_bits (s t : RegSet) : (s.diff t).bits = s.bits &&& (8191 ^^^ t.bits) := rfl
theorem meets_eq (s t : RegSet) : s.meets t = (s.bits &&& t.bits != 0) := rfl

/-! ## The steps -/

theorem decodeMove_eq (P : Program) (x : SimState) (i : Nat) (ins : Instr) :
    decodeMove P x i ins = { x with
      pc := some (P.next i)
      decodeSlots := x.decodeSlots - 1
      rob := x.rob.map fun e =>
        { e with regs := if e.regs.meets ins.src then e.regs.union ins.dst else e.regs.diff ins.dst } } :=
  rfl

theorem decodeInstr_eq (P : Program) (x : SimState) (i : Nat) (ins : Instr) (cost : InstrCost) :
    decodeInstr P x i ins cost = { x with
      pc := if isTerminator (P.zeta i) then none else some (P.next i)
      decodeSlots := x.decodeSlots - cost.decodeSlots
      rob := x.rob.map (fun e => { e with regs := e.regs.diff ins.dst }) ++
        [⟨.dec, cost.cycles, (x.rob.zipIdx.filter fun (e, _) => ins.src.meets e.regs).map (·.2),
          ins.dst, cost.units⟩] } :=
  rfl

theorem decodeStep_eq (P : Program) (x : SimState) (i : Nat) (ins : Instr) (cost : InstrCost) :
    decodeStep P x i ins cost =
      if i < P.code.size ∧ P.zeta i = 100 then decodeMove P x i ins
      else decodeInstr P x i ins cost := by
  unfold decodeStep moveRegOpcode
  by_cases h : i < P.code.size ∧ P.zeta i = 100
  · rw [if_pos (by simp [h.1, h.2]), if_pos h]
  · rw [if_neg (by simpa using h), if_neg h]

theorem retiredPrefix_nil (ok : Bool) : retiredPrefix [] ok = [] := rfl
theorem retiredPrefix_cons (e : RobEntry) (es : List RobEntry) (ok : Bool) :
    retiredPrefix (e :: es) ok =
      (ok && (e.state == .fin || e.state == .none)) ::
        retiredPrefix es (ok && (e.state == .fin || e.state == .none)) := rfl

/-- One entry under $\mathfrak{X}'''$, given whether it is retired. -/
def cycEntry (e : RobEntry) (r : Bool) : RobEntry :=
  { e with
    state :=
      if r then .none
      else if e.state == .dec then .wait
      else if e.state == .exe && e.cycles == 0 then .fin
      else e.state
    cycles := if e.state == .exe && e.cycles > 0 then e.cycles - 1 else e.cycles }

theorem cycleStep_eq (x : SimState) :
    cycleStep x = { x with
      decodeSlots := 4
      startSlots := 5
      cycle := x.cycle + 1
      units := x.units + x.rob.foldl
        (fun u e => if e.state == .exe && e.cycles == 1 then u + e.units else u) Units.zero
      rob := x.rob.zipWith cycEntry (retiredPrefix x.rob true) } :=
  rfl

/-- The cases of a transition after decoding: start ($\mathfrak{X}''$), stop, or advance a cycle
    ($\mathfrak{X}'''$). -/
def afterDecode (x : SimState) : SimState ⊕ SimState :=
  let stop : SimState ⊕ SimState := if x.pc.isNone ∧ live x = 0 then .inr x else .inl (cycleStep x)
  match readyToStart x with
  | some n => if 0 < x.startSlots then .inl (startStep x n) else stop
  | none => stop

theorem transition_eq (P : Program) (x : SimState) :
    transition P x =
      match x.pc with
      | none => some (afterDecode x)
      | some i =>
        match P.instrCost? i with
        | none => none
        | some (ins, c) =>
          if c.decodeSlots ≤ x.decodeSlots ∧ live x < 32 then some (.inl (decodeStep P x i ins c))
          else some (afterDecode x) := by
  unfold transition afterDecode
  rcases hp : x.pc with _ | i
  · rcases readyToStart x with _ | n <;> simp <;> (repeat' split) <;> simp_all
  · dsimp only
    rcases h : P.instrCost? i with _ | ⟨ins, c⟩
    · simp
    · simp only [Option.bind_eq_bind, Option.bind_some]
      rcases readyToStart x with _ | n <;> simp <;> (repeat' split) <;> simp_all

theorem zeta_of_ge (P : Program) {i : Nat} (h : P.code.size ≤ i) : P.zeta i = 0 :=
  PVM.zeta_of_ge P h

theorem isTerminator_zero : isTerminator 0 = true := rfl

theorem union_mk (a b : Nat) : (⟨a⟩ : RegSet).union ⟨b⟩ = ⟨a ||| b⟩ := rfl
theorem diff_mk (a b : Nat) : (⟨a⟩ : RegSet).diff ⟨b⟩ = ⟨a &&& (8191 ^^^ b)⟩ := rfl
theorem meets_mk (a b : Nat) : (⟨a⟩ : RegSet).meets ⟨b⟩ = (a &&& b != 0) := rfl

/-! ## Freed units and the invariant -/

/-- The fold $\mathfrak{X}'''$ uses to sum the units of entries in EXE with one cycle left. -/
def freedFold (l : List RobEntry) (z : Units) : Units :=
  l.foldl (fun u e => if e.state == .exe && e.cycles == 1 then u + e.units else u) z

theorem cycleStep_eq' (x : SimState) :
    cycleStep x = { x with
      decodeSlots := 4
      startSlots := 5
      cycle := x.cycle + 1
      units := x.units + freedFold x.rob Units.zero
      rob := x.rob.zipWith cycEntry (retiredPrefix x.rob true) } :=
  rfl

theorem freedFold_nil (z : Units) : freedFold [] z = z := rfl
theorem freedFold_cons (e : RobEntry) (l : List RobEntry) (z : Units) :
    freedFold (e :: l) z =
      freedFold l (if e.state == .exe && e.cycles == 1 then z + e.units else z) := rfl

theorem get_freedFold (f : UnitField) (l : List RobEntry) (z : Units) :
    f.get (freedFold l z) = f.get z + Sim.freed f l :=
  Sim.freed_foldl f l z

theorem freedFold_ge (f : UnitField) (l : List RobEntry) (z : Units) :
    f.get z ≤ f.get (freedFold l z) := by
  rw [get_freedFold]; omega

theorem freed_le_held (f : UnitField) : ∀ l : List RobEntry, Sim.freed f l ≤ Sim.held f l
  | [] => by simp [Sim.freed, Sim.held]
  | e :: l => by
    have ih := freed_le_held f l
    simp only [Sim.freed, Sim.held, List.map_cons, List.sum_cons] at ih ⊢
    by_cases h1 : e.state = .exe ∧ e.cycles = 1
    · rw [if_pos h1, if_pos ⟨h1.1, by omega⟩]; omega
    · rw [if_neg h1]; split <;> omega

/-- In a reachable state, the available units plus those freed this cycle stay within the initial
    units (so the Rust `u64` additions in $\mathfrak{X}'''$ cannot overflow). -/
theorem Inv.units_freed {P : Program} {s : Nat} {x : SimState} (hI : Inv P s x) (f : UnitField) :
    f.get (x.units + freedFold x.rob Units.zero) ≤ f.get Units.initial := by
  have h := hI.units f
  have := freed_le_held f x.rob
  rw [UnitField.get_add, get_freedFold, UnitField.get_zero]
  omega

theorem get_alu (u : Units) : UnitField.alu.get u = u.alu := rfl
theorem get_load (u : Units) : UnitField.load.get u = u.load := rfl
theorem get_store (u : Units) : UnitField.store.get u = u.store := rfl
theorem get_mul (u : Units) : UnitField.mul.get u = u.mul := rfl
theorem get_div (u : Units) : UnitField.div.get u = u.div := rfl

/-! ## Running the simulation -/

theorem inv_init (P : Program) (s : Nat) : Inv P s (init s) := Sim.inv_init P s

/-- A continuing transition keeps the invariant (jam-lean's `Sim.transition_spec`). -/
theorem transition_inv {P : Program} {s : Nat} {x x' : SimState} (hI : Inv P s x)
    (h : transition P x = some (.inl x')) : Inv P s x' := (Sim.transition_spec hI h).1

/-- A continuing transition advances the cycle counter by at most one and grows the buffer by at
    most one entry. -/
theorem transition_bounds {P : Program} {x x' : SimState} (h : transition P x = some (.inl x')) :
    x'.cycle ≤ x.cycle + 1 ∧ x'.rob.length ≤ x.rob.length + 1 := by
  rcases Sim.transition_inl h with ⟨i, ins, c, hpc, hc, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨rfl, hdec, hst, hstop⟩
  · unfold decodeStep
    split
    · simp [decodeMove]
    · simp [decodeInstr]
  · simp [startStep]
  · simp only [cycleStep, List.length_zipWith]; omega

theorem run_zero (P : Program) (x : SimState) : run P 0 x = none := rfl
theorem run_succ (P : Program) (f : Nat) (x : SimState) :
    run P (f + 1) x =
      match transition P x with
      | some (.inl x') => run P f x'
      | some (.inr x') => some x'
      | none => none := rfl

theorem units_initial_le (f : UnitField) : f.get Units.initial ≤ 4 := by cases f <;> decide

theorem fuel_eq (P : Program) (i : Nat) : fuel P i = 256 * (P.code.size - i + 2) := rfl

theorem blockCost?_eq (P : Program) (i : Nat) :
    P.blockCost? i = (run P (fuel P i) (init i)).map fun x => max (x.cycle - 3) 1 := rfl

theorem blockCost_eq (P : Program) (i : Nat) : P.blockCost i = (P.blockCost? i).getD 1 := rfl
