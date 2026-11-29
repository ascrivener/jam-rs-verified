import Refines.JamRecompArm64.Emit
import Refines.JamPvm.Control
import Refines.JamPvm.Terminator
import Refines.JamPvm.GasSim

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


/-! ## One index's template and charge sequence -/

theorem template_at_spec (prog : jam_pvm.program.Program) (lay : compile.Layout)
    (EL EC : List Nat) (hl : lay.entry_l.val.map (·.val) = EL)
    (hc : lay.entry_c.val.map (·.val) = EC) (hlen : EL.length = EC.length)
    (hEL : EL.length = prog.code.length)
    (i : Usize) (near : Bool) (stubs : module.StubOffsets)
    (hi : i.val < prog.code.length) (hcl : prog.code.length + 25 ≤ Usize.max) :
    compile.template_at prog lay i near stubs ⦃ xs =>
      4 * xs.val.length = stepL prog near i.val ∧
      ((programOf prog).vInst i.val = true → ∃ r cx, rins prog i.val = some r ∧
        compile.instr_ctx prog lay i r near stubs = ok cx ∧ templates.emit r cx = ok xs) ⦄ := by
  unfold compile.template_at
  step with Refines.JamPvmBlob.v_inst_spec (programOf prog) prog.code prog.mask rfl rfl i as ⟨b, hb⟩
  split
  · rename_i hbt
    have hvi : (programOf prog).vInst i.val = true := hb ▸ hbt
    step with decode_valid prog i hvi as ⟨o, r, ho, hr⟩
    subst ho
    simp only
    obtain ⟨cx, hcx, hpost⟩ := spec_eq_ok
      (instr_ctx_spec prog lay EL EC hl hc hlen hEL i r near stubs hi hcl)
    rw [hcx]; simp only [bind_ok]
    obtain ⟨n, hn, -⟩ := len_ok r near
    have hn' : templates.len r cx.near = ok n := by rw [hpost.2.2.2.2.2.1]; exact hn
    obtain ⟨xs, hxs, hlen'⟩ := spec_eq_ok (emit_len r cx n hn')
    rw [hxs]
    simp only [WP.spec_ok]
    refine ⟨?_, fun _ => ⟨r, cx, hr, hcx, hxs⟩⟩
    simp [stepL, hvi, tlen, hr, hn, okOr_ok, hlen']
  · rename_i hbf
    have hvi : (programOf prog).vInst i.val = false := by simpa [hb] using hbf
    simp [stepL, hvi]

/-- The cost the charge sequence of `j` gets. -/
noncomputable def costOf (prog : jam_pvm.program.Program) (j : Nat) : Nat :=
  (programOf prog).blockCost ((programOf prog).blockStartOf j)

theorem charge_at_spec (prog : jam_pvm.program.Program) (lay : compile.Layout)
    (EL EC : List Nat) (hl : lay.entry_l.val.map (·.val) = EL)
    (hc : lay.entry_c.val.map (·.val) = EC) (hlen : EL.length = EC.length)
    (hEL : EL.length = prog.code.length)
    (j : Usize) (near : Bool) (stubs : module.StubOffsets)
    (hj : j.val < prog.code.length) (hcl : 256 * (prog.code.length + 2) ≤ Usize.max) :
    compile.charge_at prog lay j near stubs ⦃ xs =>
      4 * xs.val.length = (if (programOf prog).vInst j.val then chSize near else 0) ∧
      ((programOf prog).vInst j.val = true → ∃ cx cost, cost.val = costOf prog j.val ∧
        compile.charge_ctx prog lay j near stubs = ok cx ∧
        templates.emit_charge cost cx = ok xs) ⦄ := by
  unfold compile.charge_at
  step with Refines.JamPvmBlob.v_inst_spec (programOf prog) prog.code prog.mask rfl rfl j as ⟨b, hb⟩
  split
  · rename_i hbt
    have hvi : (programOf prog).vInst j.val = true := hb ▸ hbt
    step with decode_valid prog j hvi as ⟨o, r, ho, hr⟩
    subst ho
    simp only
    obtain ⟨cx, hcx, hpost⟩ := spec_eq_ok
      (charge_ctx_spec prog lay EL EC hl hc hlen j near stubs (by omega))
    rw [hcx]; simp only [bind_ok]
    step with Refines.JamPvm.block_start_of_spec prog j (by omega) as ⟨s, hs⟩
    step with Refines.JamPvm.Gas.block_cost_spec prog s hcl as ⟨cost, hcost⟩
    obtain ⟨n, hn, -⟩ := charge_len_ok near
    have hn' : templates.misc.charge_len cx.near = ok n := by rw [hpost.2.2.2.2.2.1]; exact hn
    obtain ⟨xs, hxs, hlen'⟩ := spec_eq_ok (charge_emit_len cost cx n hn')
    have hxs' : templates.emit_charge cost cx = ok xs := by
      unfold templates.emit_charge; exact hxs
    rw [hxs']
    simp only [WP.spec_ok]
    refine ⟨?_, fun _ => ⟨cx, cost, by rw [hcost, hs]; rfl, by first | exact hcx | rfl,
      by first | exact hxs' | rfl⟩⟩
    simp [hvi, chSize, templates.charge_len, hn, okOr_ok, hlen']
  · rename_i hbf
    have hvi : (programOf prog).vInst j.val = false := by simpa [hb] using hbf
    simp [hvi]


/-! ## The emit loops -/

theorem usize_ofNat_val (i : Usize) : (⟨BitVec.ofNat _ i.val⟩ : Usize) = i := by
  cases i; simp [UScalar.val]

/-- The template emitted at `j`. -/
noncomputable def TB (prog : jam_pvm.program.Program) (lay : compile.Layout) (near : Bool)
    (stubs : module.StubOffsets) (j : Nat) : alloc.vec.Vec encode.Inst :=
  okOr (compile.template_at prog lay ⟨BitVec.ofNat _ j⟩ near stubs) emptyVec

/-- The charge sequence emitted at `j`. -/
noncomputable def CB (prog : jam_pvm.program.Program) (lay : compile.Layout) (near : Bool)
    (stubs : module.StubOffsets) (j : Nat) : alloc.vec.Vec encode.Inst :=
  okOr (compile.charge_at prog lay ⟨BitVec.ofNat _ j⟩ near stubs) emptyVec

theorem emit_all_loop0_spec (s : Slice U8) (s1 : Slice Bool) (s2 : Slice U32)
    (lay : compile.Layout) (EL EC : List Nat) (hl : lay.entry_l.val.map (·.val) = EL)
    (hc : lay.entry_c.val.map (·.val) = EC) (hlen : EL.length = EC.length)
    (hEL : EL.length = s.length) (near : Bool) (stubs : module.StubOffsets)
    (code : alloc.vec.Vec U8) (i : Usize)
    (hU : Usize.max = 2 ^ 64 - 1) (hn : s.length ≤ 2 ^ 25) (hi : i.val ≤ s.length)
    (hcode : code.length + 4 * maxLen * (s.length - i.val) ≤ 2 ^ 50) :
    compile.emit_all_loop0 s s1 s2 lay near stubs code i ⦃ r =>
      r.val.map (·.bv) = code.val.map (·.bv) ++
        ((List.range s.length).drop i.val).flatMap
          (fun j => bytesOf (TB ⟨s, s1, s2⟩ lay near stubs j)) ⦄ := by
  unfold compile.emit_all_loop0
  dsimp only
  split
  · have hlt : i.val < s.length := by scalar_tac
    obtain ⟨xs, hxs, hxl, -⟩ := spec_eq_ok (template_at_spec ⟨s, s1, s2⟩ lay EL EC hl hc hlen hEL i
      near stubs hlt (by rw [hU]; simp only at *; omega))
    rw [hxs]; simp only [bind_ok]
    have hsl := stepL_le ⟨s, s1, s2⟩ near i.val
    have hxb : xs.val.length ≤ maxLen := by omega
    have hcode' : code.val.length + 4 * maxLen ≤ 2 ^ 50 := by
      have : 1 ≤ s.length - i.val := by omega
      have : 4 * maxLen * 1 ≤ 4 * maxLen * (s.length - i.val) := Nat.mul_le_mul_left _ this
      simp only [alloc.vec.Vec.length] at hcode; omega
    step with push_insts_spec code xs (by rw [hU]; simp only [alloc.vec.Vec.length]; omega)
      as ⟨c1, hc1⟩
    step as ⟨i2, hi2⟩
    step with emit_all_loop0_spec s s1 s2 lay EL EC hl hc hlen hEL near stubs c1 i2 hU hn
      (by scalar_tac)
      (by have := congrArg List.length hc1; simp [bytesOf_eq, listBytes_length] at this
          simp only [alloc.vec.Vec.length] at *; rw [this]
          have : s.length - i.val = (s.length - i2.val) + 1 := by scalar_tac
          rw [this] at hcode; simp only [maxLen] at *; rw [Nat.mul_succ] at hcode; omega)
      as ⟨r, hr⟩
    rw [hr, hc1, List.append_assoc, hi2]
    congr 1
    conv_rhs => rw [List.drop_eq_getElem_cons (by simpa using hlt)]
    rw [List.flatMap_cons, List.getElem_range]
    congr 1
    simp [TB, usize_ofNat_val, hxs, okOr_ok]
  · have : s.length ≤ i.val := by scalar_tac
    simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by simpa using this)]
    simp
termination_by s.length - i.val
decreasing_by all_goals scalar_decr_tac


theorem chSize_le (near : Bool) : chSize near ≤ 4 * maxLen := by
  obtain ⟨c, hc, hcb⟩ := charge_len_ok' near
  simp [chSize, hc, okOr_ok]; omega

theorem emit_all_loop1_spec (s : Slice U8) (s1 : Slice Bool) (s2 : Slice U32)
    (lay : compile.Layout) (EL EC : List Nat) (hl : lay.entry_l.val.map (·.val) = EL)
    (hc : lay.entry_c.val.map (·.val) = EC) (hlen : EL.length = EC.length)
    (hEL : EL.length = s.length) (near : Bool) (stubs : module.StubOffsets)
    (code : alloc.vec.Vec U8) (j : Usize)
    (hU : Usize.max = 2 ^ 64 - 1) (hn : s.length ≤ 2 ^ 25) (hj : j.val ≤ s.length)
    (hcode : code.length + 4 * maxLen * (s.length - j.val) ≤ 2 ^ 50) :
    compile.emit_all_loop1 s s1 s2 lay near stubs code j ⦃ r =>
      r.val.map (·.bv) = code.val.map (·.bv) ++
        ((List.range s.length).drop j.val).flatMap
          (fun k => bytesOf (CB ⟨s, s1, s2⟩ lay near stubs k)) ⦄ := by
  unfold compile.emit_all_loop1
  dsimp only
  split
  · have hlt : j.val < s.length := by scalar_tac
    obtain ⟨xs, hxs, hxl, -⟩ := spec_eq_ok (charge_at_spec ⟨s, s1, s2⟩ lay EL EC hl hc hlen hEL j
      near stubs hlt (by rw [hU]; simp only at *; omega))
    rw [hxs]; simp only [bind_ok]
    have hsl := chSize_le near
    have hxb : xs.val.length ≤ maxLen := by split at hxl <;> omega
    have hcode' : code.val.length + 4 * maxLen ≤ 2 ^ 50 := by
      have : 1 ≤ s.length - j.val := by omega
      have : 4 * maxLen * 1 ≤ 4 * maxLen * (s.length - j.val) := Nat.mul_le_mul_left _ this
      simp only [alloc.vec.Vec.length] at hcode; omega
    step with push_insts_spec code xs (by rw [hU]; simp only [alloc.vec.Vec.length]; omega)
      as ⟨c1, hc1⟩
    step as ⟨j2, hj2⟩
    step with emit_all_loop1_spec s s1 s2 lay EL EC hl hc hlen hEL near stubs c1 j2 hU hn
      (by scalar_tac)
      (by have := congrArg List.length hc1; simp [bytesOf_eq, listBytes_length] at this
          simp only [alloc.vec.Vec.length] at *; rw [this]
          have : s.length - j.val = (s.length - j2.val) + 1 := by scalar_tac
          rw [this] at hcode; simp only [maxLen] at *; rw [Nat.mul_succ] at hcode; omega)
      as ⟨r, hr⟩
    rw [hr, hc1, List.append_assoc, hj2]
    congr 1
    conv_rhs => rw [List.drop_eq_getElem_cons (by simpa using hlt)]
    rw [List.flatMap_cons, List.getElem_range]
    congr 1
    simp [CB, usize_ofNat_val, hxs, okOr_ok]
  · have : s.length ≤ j.val := by scalar_tac
    simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by simpa using this)]
    simp
termination_by s.length - j.val
decreasing_by all_goals scalar_decr_tac


/-- The djump table entry for 𝐣_k = `t`. -/
noncomputable def djVal (P : PVM.Program) (EL EC : List Nat) (p t : Nat) : Nat :=
  if P.isBlockStart t then entryVal EL EC false t p else p

theorem emit_all_loop2_spec (s : Slice U8) (s1 : Slice Bool) (s2 : Slice U32)
    (lay : compile.Layout) (EL EC : List Nat) (hl : lay.entry_l.val.map (·.val) = EL)
    (hc : lay.entry_c.val.map (·.val) = EC) (hlen : EL.length = EC.length)
    (stubs : module.StubOffsets) (djump : alloc.vec.Vec U64) (k : Usize)
    (hU : Usize.max = 2 ^ 64 - 1) (hn : s.length ≤ 2 ^ 25) (hk : k.val ≤ s2.length)
    (hd : djump.val.map (·.val) =
      (List.range k.val).map (fun m => djVal (programOf ⟨s, s1, s2⟩) EL EC stubs.panic.val
        (s2.val.getD m 0#u32).val)) :
    compile.emit_all_loop2 s s1 s2 lay stubs djump k ⦃ r => r.1 = stubs ∧
      r.2.val.map (·.val) = (List.range s2.length).map (fun m =>
        djVal (programOf ⟨s, s1, s2⟩) EL EC stubs.panic.val (s2.val.getD m 0#u32).val) ⦄ := by
  have hdl : djump.val.length = k.val := by have := congrArg List.length hd; simpa using this
  have hj2 : s2.length < 2 ^ 64 := by have := usize_val_lt k; scalar_tac
  have hrange : List.range (k.val + 1) = List.range k.val ++ [k.val] := List.range_succ
  unfold compile.emit_all_loop2
  dsimp only
  split
  · have hlt : k.val < s2.length := by scalar_tac
    step with Slice.index_usize_spec s2 k (by scalar_tac) as ⟨x, hx⟩
    step with UScalar.cast_inBounds_spec .Usize x (by scalar_tac) as ⟨t, ht⟩
    step with Refines.JamPvm.is_block_start_spec ⟨s, s1, s2⟩ t (by rw [hU]; simp only; omega)
      as ⟨b, hb⟩
    have hxv : (s2.val.getD k.val 0#u32).val = t.val := by
      rw [ht, hx, List.getD_eq_getElem _ _ (by scalar_tac)]
    have hxv' : ((s2.val)[k.val]?.getD 0#u32).val = t.val := by
      rw [← hxv, List.getD_eq_getElem?_getD]
    split
    · rename_i hbt
      step with entry_spec lay EL EC hl hc hlen false t stubs.panic as ⟨e, he⟩
      step with alloc.vec.Vec.push_spec djump e (by scalar_tac) as ⟨d1, hd1⟩
      step as ⟨k1, hk1⟩
      apply emit_all_loop2_spec s s1 s2 lay EL EC hl hc hlen stubs d1 k1 hU hn (by scalar_tac)
      rw [hd1, hk1, hrange, List.map_append, List.map_append, hd]
      simp [djVal, hxv', ← hb, hbt, he]
    · rename_i hbf
      step with alloc.vec.Vec.push_spec djump stubs.panic (by scalar_tac) as ⟨d1, hd1⟩
      step as ⟨k1, hk1⟩
      apply emit_all_loop2_spec s s1 s2 lay EL EC hl hc hlen stubs d1 k1 hU hn (by scalar_tac)
      rw [hd1, hk1, hrange, List.map_append, List.map_append, hd]
      have : (programOf ⟨s, s1, s2⟩).isBlockStart t.val = false := by simpa [hb] using hbf
      simp [djVal, hxv', this]
  · have hk' : k.val = s2.length := by scalar_tac
    simp only [WP.spec_ok, true_and]
    rw [← hk']; exact hd
termination_by s2.length - k.val
decreasing_by all_goals scalar_decr_tac


/-! ## The emit pass -/

theorem flatMap_length_le {α β : Type} (l : List α) (f : α → List β) (c : Nat)
    (h : ∀ x ∈ l, (f x).length ≤ c) : (l.flatMap f).length ≤ c * l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
    have := h x (by simp); have := ih (fun y hy => h y (by simp [hy])); omega

theorem TB_len (prog : jam_pvm.program.Program) (lay : compile.Layout)
    (EL EC : List Nat) (hl : lay.entry_l.val.map (·.val) = EL)
    (hc : lay.entry_c.val.map (·.val) = EC) (hlen : EL.length = EC.length)
    (hEL : EL.length = prog.code.length) (hU : Usize.max = 2 ^ 64 - 1)
    (hn : prog.code.length ≤ 2 ^ 25) (near : Bool) (stubs : module.StubOffsets) (j : Nat)
    (hj : j < prog.code.length) :
    4 * (TB prog lay near stubs j).val.length = stepL prog near j := by
  have hjv : (⟨BitVec.ofNat _ j⟩ : Usize).val = j := by
    simp [UScalar.val]; apply Nat.mod_eq_of_lt
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
  obtain ⟨xs, hxs, hxl, -⟩ := spec_eq_ok (template_at_spec prog lay EL EC hl hc hlen hEL
    ⟨BitVec.ofNat _ j⟩ near stubs (by rw [hjv]; exact hj) (by rw [hU]; omega))
  rw [TB, hxs, okOr_ok, hxl, hjv]

theorem CB_len (prog : jam_pvm.program.Program) (lay : compile.Layout)
    (EL EC : List Nat) (hl : lay.entry_l.val.map (·.val) = EL)
    (hc : lay.entry_c.val.map (·.val) = EC) (hlen : EL.length = EC.length)
    (hEL : EL.length = prog.code.length) (hU : Usize.max = 2 ^ 64 - 1)
    (hn : prog.code.length ≤ 2 ^ 25) (near : Bool) (stubs : module.StubOffsets) (j : Nat)
    (hj : j < prog.code.length) :
    4 * (CB prog lay near stubs j).val.length =
      (if (programOf prog).vInst j then chSize near else 0) := by
  have hjv : (⟨BitVec.ofNat _ j⟩ : Usize).val = j := by
    simp [UScalar.val]; apply Nat.mod_eq_of_lt
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
  obtain ⟨xs, hxs, hxl, -⟩ := spec_eq_ok (charge_at_spec prog lay EL EC hl hc hlen hEL
    ⟨BitVec.ofNat _ j⟩ near stubs (by rw [hjv]; exact hj) (by rw [hU]; omega))
  rw [CB, hxs, okOr_ok, hxl, hjv]

/-- The stub offsets the compiler uses. -/
noncomputable def stubsR : module.StubOffsets := okOr templates.stub_offsets stubsConst

theorem stubsR_eq : templates.stub_offsets = ok stubsR := by
  obtain ⟨_, _, s', _, _, hs', -⟩ := stub_offsets_dispatch
  rw [hs', stubsR, hs', okOr_ok]

theorem emit_all_spec (prog : jam_pvm.program.Program) (lay : compile.Layout) (near : Bool)
    (EL EC : List Nat) (hl : lay.entry_l.val.map (·.val) = EL)
    (hc : lay.entry_c.val.map (·.val) = EC) (hlen : EL.length = EC.length)
    (hEL : EL.length = prog.code.length)
    (hU : Usize.max = 2 ^ 64 - 1) (hn : prog.code.length ≤ 2 ^ 25) :
    compile.emit_all prog lay near ⦃ m =>
      m.code.val.map (·.bv) = bytesOf (okOr (templates.emit_stubs near) emptyVec) ++
        (List.range prog.code.length).flatMap (fun j => bytesOf (TB prog lay near stubsR j)) ++
        (List.range prog.code.length).flatMap (fun j => bytesOf (CB prog lay near stubsR j)) ∧
      m.entry_l = lay.entry_l ∧ m.entry_c = lay.entry_c ∧ m.stubs = stubsR ∧
      m.djump.val.map (·.val) = (List.range prog.jump_table.length).map (fun k =>
        djVal (programOf prog) EL EC stubsR.panic.val (prog.jump_table.val.getD k 0#u32).val) ⦄ := by
  obtain ⟨a, b, -, -, hab, hal, hbl⟩ := spec_eq_ok (emit_stubs_spec near)
  obtain ⟨xs, hxs, hxl⟩ : ∃ xs, templates.emit_stubs near = ok xs ∧ xs.val.length ≤ 2 * maxLen := by
    obtain ⟨xs, hxs, a', b', ha', hb', hx, hal', hbl'⟩ := spec_eq_ok (emit_stubs_spec near)
    exact ⟨xs, hxs, by rw [hx]; simp only [List.length_append, alloc.vec.Vec.length] at *; omega⟩
  have heta : jam_pvm.program.Program.mk prog.code prog.mask prog.jump_table = prog := rfl
  unfold compile.emit_all
  rw [stubsR_eq, hxs]; simp only [bind_ok]
  step with push_insts_spec (alloc.vec.Vec.new U8) xs
    (by rw [hU]; simp only [alloc.vec.Vec.length, maxLen] at *; simp; omega) as ⟨c0, hc0⟩
  have hc0l : c0.val.length ≤ 8 * maxLen := by
    have := congrArg List.length hc0; simp [bytesOf_eq, listBytes_length] at this
    rw [this]; simp only [maxLen] at *; omega
  step with emit_all_loop0_spec prog.code prog.mask prog.jump_table lay EL EC hl hc hlen hEL near
    stubsR c0 0#usize hU hn (by simp)
    (by have : 4 * 65536 * prog.code.length ≤ 4 * 65536 * 2 ^ 25 := Nat.mul_le_mul_left _ hn
        simp only [alloc.vec.Vec.length, Slice.length, maxLen] at *; simp
        omega) as ⟨c1, hc1⟩
  rw [heta] at hc1
  have hc1l : c1.val.length ≤ 8 * maxLen + 4 * maxLen * prog.code.length := by
    have := congrArg List.length hc1
    simp only [List.length_map, List.length_append, List.drop_zero] at this
    rw [this]
    have := flatMap_length_le (List.range prog.code.length)
      (fun j => bytesOf (TB prog lay near stubsR j)) (4 * maxLen) (by
        intro j hj
        rw [bytesOf_eq, listBytes_length, TB_len prog lay EL EC hl hc hlen hEL hU hn near stubsR j
          (by simpa using hj)]
        exact stepL_le prog near j)
    simp only [List.length_range] at this
    omega
  step with emit_all_loop1_spec prog.code prog.mask prog.jump_table lay EL EC hl hc hlen hEL near
    stubsR c1 0#usize hU hn (by simp)
    (by have : 4 * 65536 * prog.code.length ≤ 4 * 65536 * 2 ^ 25 := Nat.mul_le_mul_left _ hn
        simp only [alloc.vec.Vec.length, Slice.length, maxLen] at *; simp
        omega) as ⟨c2, hc2⟩
  rw [heta] at hc2
  step with emit_all_loop2_spec prog.code prog.mask prog.jump_table lay EL EC hl hc hlen stubsR
    (alloc.vec.Vec.new U64) 0#usize hU hn (by simp) (by simp) as ⟨st, dj, hst, hdj⟩
  rw [heta] at hdj
  subst hst
  refine ⟨?_, rfl, hdj⟩
  rw [hc2, hc1, hc0, okOr_ok]
  simp

end Refines.JamRecompArm64.Lay
