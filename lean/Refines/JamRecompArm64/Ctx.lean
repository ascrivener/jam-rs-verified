import Refines.JamRecompArm64.Emit
import Refines.JamPvm.Control
import Refines.JamPvm.Terminator

/-! # The emitter contexts the compiler builds

`entry`, `resolve`, `static_target`, `instr_ctx` and `charge_ctx` compute the facts `CtxFor`
asks for, through `jam-pvm`'s proved `next`, `sjump`, `branch` and `is_terminator`. -/

namespace Refines.JamRecompArm64.Lay

open Aeneas Aeneas.Std Result WP jam_recomp_arm64 Bridge.Pvm RecompilerCore

theorem usize_val_lt (n : Usize) : n.val < 2 ^ 64 := by
  have : n.val ≤ Usize.max := by scalar_tac
  rcases Usize.bounds_eq with h | h <;> rw [h] at this <;>
    simp [U32.max, U64.max, U32.numBits, U64.numBits] at this <;> omega

/-- On a 64-bit target (`2^32 < Usize.max`, as every `jam-pvm` theorem assumes), `usize` is 64
    bits wide. -/
theorem usize_max_eq (h : 2 ^ 32 < Usize.max) : Usize.max = 2 ^ 64 - 1 := by
  rcases Usize.bounds_eq with h' | h' <;> rw [h'] at h ⊢ <;>
    simp [U32.max, U64.max, U32.numBits, U64.numBits] at h ⊢

/-- `resolve` is `staticResolve`, read through `statusOf`. -/
theorem resolve_spec (prog : jam_pvm.program.Program) (i : Usize) (ins : jam_pvm.instr.Instr)
    (hc : prog.code.length + 25 ≤ Usize.max) (hi : i.val + 25 ≤ Usize.max) :
    compile.resolve prog i ins ⦃ o => o.map (fun p => (statusOf p.1, p.2.val)) =
      staticResolve (programOf prog) i.val (Instr.toLean ins) ⦄ := by
  unfold compile.resolve
  cases ins with
  | NoArgs o =>
    cases o
    · simp [staticResolve, Instr.toLean, NoArgsOp.toLean]
    · simp only
      step with Refines.JamPvm.next_spec prog i hi as ⟨n, hn⟩
      have hnb := usize_val_lt n
      step with UScalar.hcast_inBounds_spec .I128 n
        (by rw [IScalar.max_IScalarTy_I128_eq, I128.max]; simp [I128.numBits]; omega) as ⟨b, hb⟩
      step with Refines.JamPvm.sjump_spec prog i b hc as ⟨p, hp1, hp2⟩
      simp only [Option.map_some, staticResolve, Instr.toLean, NoArgsOp.toLean]
      rw [hb, hn] at hp1 hp2
      exact congrArg some (Prod.ext hp1 hp2)
    · simp [staticResolve, Instr.toLean, NoArgsOp.toLean]
  | OneOffset o x =>
    simp only
    step with Refines.JamPvm.sjump_spec prog i x hc as ⟨p, hp1, hp2⟩
    simp only [Option.map_some, staticResolve, Instr.toLean]
    exact congrArg some (Prod.ext hp1 hp2)
  | RegImmOffset o a x y =>
    cases o <;> simp only
    · step with Refines.JamPvm.sjump_spec prog i y hc as ⟨p, hp1, hp2⟩
      simp only [Option.map_some, staticResolve, Instr.toLean, RegImmOffsetOp.toLean]
      exact congrArg some (Prod.ext hp1 hp2)
    all_goals
      step with Refines.JamPvm.branch_spec prog i y true hc hi as ⟨p, hp1, hp2⟩
      simp only [Option.map_some, staticResolve, Instr.toLean, RegImmOffsetOp.toLean]
      exact congrArg some (Prod.ext hp1 hp2)
  | TwoRegOffset o a b x =>
    simp only
    step with Refines.JamPvm.branch_spec prog i x true hc hi as ⟨p, hp1, hp2⟩
    simp only [Option.map_some, staticResolve, Instr.toLean]
    exact congrArg some (Prod.ext hp1 hp2)
  | _ => simp [staticResolve, Instr.toLean]


/-- The entry table value for (`ch`, `j`): `EL[j]` / `EC[j]`, or `p` beyond the table. -/
def entryVal (EL EC : List Nat) (ch : Bool) (j p : Nat) : Nat :=
  if j < EL.length then (if ch then EL.getD j 0 else EC.getD j 0) else p

theorem entry_spec (lay : compile.Layout) (EL EC : List Nat)
    (hl : lay.entry_l.val.map (·.val) = EL) (hc : lay.entry_c.val.map (·.val) = EC)
    (hlen : EL.length = EC.length) (ch : Bool) (j : Usize) (p : U64) :
    compile.entry lay ch j p ⦃ r => r.val = entryVal EL EC ch j.val p.val ⦄ := by
  have hl' : lay.entry_l.val.length = EL.length := by rw [← hl]; simp
  have hc' : lay.entry_c.val.length = EC.length := by rw [← hc]; simp
  unfold compile.entry entryVal
  dsimp only
  split
  · have hj : j.val < EL.length := by scalar_tac
    split
    · rw [alloc.vec.Vec.index_slice_index]
      apply spec_mono (alloc.vec.Vec.index_usize_spec _ _ (by scalar_tac))
      intro r hr
      simp [hj, hr, ← hl, List.getElem?_eq_getElem (show j.val < lay.entry_l.val.length by omega)]
    · rw [alloc.vec.Vec.index_slice_index]
      apply spec_mono (alloc.vec.Vec.index_usize_spec _ _ (by scalar_tac))
      intro r hr
      simp [hj, hr, ← hc, List.getElem?_eq_getElem (show j.val < lay.entry_c.val.length by omega)]
  · have hj : ¬ j.val < EL.length := by scalar_tac
    simp [hj]

/-- The static target's value: the charging entry of a resolved target that continues, the
    panic stub for one that does not, 0 for instructions without one. -/
def targetVal (P : PVM.Program) (EL EC : List Nat) (i : Nat) (ins : PVM.Instr) (p : Nat) : Nat :=
  match staticResolve P i ins with
  | none => 0
  | some r => if r.1 = .cont then entryVal EL EC false r.2 p else p

theorem static_target_spec (prog : jam_pvm.program.Program) (lay : compile.Layout)
    (EL EC : List Nat) (hl : lay.entry_l.val.map (·.val) = EL)
    (hc : lay.entry_c.val.map (·.val) = EC) (hlen : EL.length = EC.length)
    (i : Usize) (ins : jam_pvm.instr.Instr) (p : U64)
    (hcl : prog.code.length + 25 ≤ Usize.max) (hi : i.val + 25 ≤ Usize.max) :
    compile.static_target prog lay i ins p ⦃ r =>
      r.val = targetVal (programOf prog) EL EC i.val (Instr.toLean ins) p.val ⦄ := by
  unfold compile.static_target targetVal
  step with resolve_spec prog i ins hcl hi as ⟨o, ho⟩
  rw [← ho]
  cases o with
  | none => simp
  | some q =>
    obtain ⟨st, t⟩ := q
    simp only [Option.map_some]
    cases st <;> simp only [statusOf, reduceCtorEq, ↓reduceIte]
    · exact entry_spec lay EL EC hl hc hlen false t p
    all_goals simp


theorem zeta_of_lt (prog : jam_pvm.program.Program) (i : Nat) (h : i < prog.code.val.length) :
    (programOf prog).zeta i = (prog.code.val[i]).val := by
  have hs : i < (byteArray prog.code).size := by simpa [Slice.length] using h
  simp only [PVM.Program.zeta, programOf_code]
  rw [getElem?_pos (byteArray prog.code) i hs]
  simp [byteArray_getElem_toNat prog.code i hs]

/-- The facts `instr_ctx` establishes. -/
theorem instr_ctx_spec (prog : jam_pvm.program.Program) (lay : compile.Layout)
    (EL EC : List Nat) (hl : lay.entry_l.val.map (·.val) = EL)
    (hc : lay.entry_c.val.map (·.val) = EC) (hlen : EL.length = EC.length)
    (hEL : EL.length = prog.code.length)
    (i : Usize) (ins : jam_pvm.instr.Instr) (near : Bool) (stubs : module.StubOffsets)
    (hi : i.val < prog.code.length) (hcl : prog.code.length + 25 ≤ Usize.max) :
    compile.instr_ctx prog lay i ins near stubs ⦃ cx =>
      cx.at.val = EL.getD i.val 0 ∧
      cx.term = PVM.isTerminator ((programOf prog).zeta i.val) ∧
      cx.cont.val = entryVal EL EC (!cx.term) ((programOf prog).next i.val) stubs.panic.val ∧
      cx.target.val = targetVal (programOf prog) EL EC i.val (Instr.toLean ins) stubs.panic.val ∧
      cx.i.val = i.val % 2 ^ 32 ∧ cx.near = near ∧ cx.stubs = stubs ∧
      cx.djump_len.val = prog.jump_table.length % 2 ^ 64 ⦄ := by
  have hl' : lay.entry_l.val.length = EL.length := by rw [← hl]; simp
  unfold compile.instr_ctx
  step with Slice.index_usize_spec prog.code i (by scalar_tac) as ⟨b, hb⟩
  step with Refines.JamPvm.is_terminator_spec b as ⟨term, hterm⟩
  step with Refines.JamPvm.next_spec prog i (by scalar_tac) as ⟨nx, hnx⟩
  step with alloc.vec.Vec.index_usize_spec lay.entry_l i (by scalar_tac) as ⟨a, ha⟩
  step with entry_spec lay EL EC hl hc hlen (decide (¬term = true)) nx stubs.panic as ⟨c, hcv⟩
  step with static_target_spec prog lay EL EC hl hc hlen i ins stubs.panic hcl (by scalar_tac)
    as ⟨t, ht⟩
  step as ⟨i5, hi5⟩
  step as ⟨i7, hi7⟩
  have hz : (programOf prog).zeta i.val = b.val := by
    rw [hb]; exact zeta_of_lt prog i.val (by simpa [Slice.length] using hi)
  refine ⟨?_, ?_, ?_, ht, ?_, ?_⟩
  · simp [ha, ← hl, List.getElem?_eq_getElem (show i.val < lay.entry_l.val.length by omega)]
  · rw [hterm, hz]
  · rw [hcv, hnx]; cases term <;> rfl
  · rw [hi5, UScalar.cast_val_eq]; simp
  · rw [hi7, UScalar.cast_val_eq]; simp

/-- The facts `charge_ctx` establishes. -/
theorem charge_ctx_spec (prog : jam_pvm.program.Program) (lay : compile.Layout)
    (EL EC : List Nat) (hl : lay.entry_l.val.map (·.val) = EL)
    (hc : lay.entry_c.val.map (·.val) = EC) (hlen : EL.length = EC.length)
    (j : Usize) (near : Bool) (stubs : module.StubOffsets) (hj : j.val < EL.length) :
    compile.charge_ctx prog lay j near stubs ⦃ cx =>
      cx.at.val = EC.getD j.val 0 ∧ cx.cont.val = EL.getD j.val 0 ∧ cx.target.val = 0 ∧
      cx.i.val = j.val % 2 ^ 32 ∧ cx.term = false ∧ cx.near = near ∧ cx.stubs = stubs ∧
      cx.djump_len.val = prog.jump_table.length % 2 ^ 64 ⦄ := by
  have hl' : lay.entry_l.val.length = EL.length := by rw [← hl]; simp
  have hc' : lay.entry_c.val.length = EC.length := by rw [← hc]; simp
  unfold compile.charge_ctx
  rw [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_slice_index]
  step with alloc.vec.Vec.index_usize_spec lay.entry_c j (by scalar_tac) as ⟨a, ha⟩
  apply spec_bind (alloc.vec.Vec.index_usize_spec lay.entry_l j (by scalar_tac))
  intro c hcv
  step as ⟨i2, hi2⟩
  step as ⟨i4, hi4⟩
  refine ⟨?_, ?_, rfl, ?_, ?_⟩
  · simp [ha, ← hc, List.getElem?_eq_getElem (show j.val < lay.entry_c.val.length by omega)]
  · simp [hcv, ← hl, List.getElem?_eq_getElem (show j.val < lay.entry_l.val.length by omega)]
  · rw [hi2, UScalar.cast_val_eq]; simp
  · rw [hi4, UScalar.cast_val_eq]; simp

end Refines.JamRecompArm64.Lay
