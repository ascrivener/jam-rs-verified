import Refines.JamRecompArm64.Backend
import Refines.JamRecompArm64.Templates
import Refines.JamPvm.Blob
import Refines.JamPvm.Decode
import Spec.Recomp.Walk

/-! # The compiler's layout pass, as a function of the program

`compile.layout prog near` computes, for every index `j < |𝐜|`, the no-charge entry
`offL j` (if `vInst j`) and the charging entry `offC j`, where templates are laid out
contiguously after the stubs and the charge sequences after the templates. -/

namespace Refines.JamRecompArm64.Lay

open Aeneas Aeneas.Std Result WP jam_recomp_arm64 Bridge.Pvm

variable (prog : jam_pvm.program.Program) (near : Bool)

/-- The Rust instruction decoded at `j`. -/
noncomputable def rins (j : Nat) : Option jam_pvm.instr.Instr :=
  ((programOf prog).decode j).bind rustInstr

/-- The template length (in instructions) at `j`, 0 where nothing decodes. -/
noncomputable def tlen (j : Nat) : Nat :=
  match rins prog j with
  | some r => (okOr (templates.len r near) 0#usize).val
  | none => 0

/-- The bytes the template of `j` occupies (0 if `j` is not a valid start). -/
noncomputable def stepL (j : Nat) : Nat :=
  if (programOf prog).vInst j then 4 * tlen prog near j else 0

/-- The no-charge entry of `j`, given the start `S` of the templates. -/
noncomputable def offL (S : Nat) : Nat → Nat
  | 0 => S
  | j + 1 => offL S j + stepL prog near j

/-! ## Facts about the model -/

theorem okOr_ok {α : Type} (a d : α) : okOr (ok a) d = a := by
  unfold okOr
  have h : ∃ x, (ok a : Result α) = ok x := ⟨a, rfl⟩
  rw [dif_pos h]
  exact (Result.ok_injective (Classical.choose_spec h)).symm

theorem rustInstr_toLean (r : jam_pvm.instr.Instr) : rustInstr (Instr.toLean r) = some r := by
  unfold rustInstr
  have h : ∃ r', Instr.toLean r' = Instr.toLean r := ⟨r, rfl⟩
  rw [dif_pos h]
  exact congrArg some (Bridge.Pvm.Instr.toLean_injective (Classical.choose_spec h))

theorem tlen_le (j : Nat) : tlen prog near j ≤ maxLen := by
  unfold tlen
  split
  · rename_i r _
    obtain ⟨n, hn, hb⟩ := len_ok r near
    rw [hn, okOr_ok]; exact hb
  · simp [maxLen]

theorem stepL_le (j : Nat) : stepL prog near j ≤ 4 * maxLen := by
  unfold stepL; split
  · have := tlen_le prog near j; omega
  · omega

theorem offL_le (S j : Nat) : offL prog near S j ≤ S + 4 * maxLen * j := by
  induction j with
  | zero => simp [offL]
  | succ j ih => simp only [offL]; have := stepL_le prog near j; rw [Nat.mul_succ]; omega

theorem offL_mono (S : Nat) {j k : Nat} (h : j ≤ k) : offL prog near S j ≤ offL prog near S k := by
  induction k with
  | zero => rw [Nat.le_zero.mp h]
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · simp only [offL]; have := ih (by omega); omega
    · exact Nat.le_refl _


/-! ## Loop 0: the no-charge entries -/

/-- The value `entry_l[j]` should have. -/
noncomputable def entL (S panic : Nat) (j : Nat) : Nat :=
  if (programOf prog).vInst j then offL prog near S j else panic

theorem decode_valid (j : Usize) (hv : (programOf prog).vInst j.val = true) :
    jam_pvm.decode.decode prog.code prog.mask j ⦃ o => ∃ r, o = some r ∧ rins prog j.val = some r ⦄ := by
  apply spec_mono (Refines.JamPvm.decode_spec (programOf prog) prog.code prog.mask rfl rfl j)
  intro o ho
  obtain ⟨ins, hins⟩ := Spec.Recomp.decode_some_of_vInst hv
  cases o with
  | none => rw [hins] at ho; cases ho
  | some r =>
    refine ⟨r, rfl, ?_⟩
    simp only [Option.map_some] at ho
    simp [rins, ← ho, rustInstr_toLean]

theorem layout_loop0_spec (S : Nat) (stubs : module.StubOffsets)
    (entry_l : alloc.vec.Vec U64) (valid : alloc.vec.Vec Bool) (off : U64) (i : Usize)
    (hn : prog.code.length ≤ 2 ^ 25) (hS : S ≤ 2 ^ 32) (hi : i.val ≤ prog.code.length)
    (hel : entry_l.val.map (·.val) = (List.range i.val).map (entL prog near S stubs.panic.val))
    (hv : valid.val = (List.range i.val).map (programOf prog).vInst)
    (ho : off.val = offL prog near S i.val) :
    compile.layout_loop0 prog.code prog.mask near stubs entry_l valid off i ⦃ r =>
      r.1 = stubs ∧
      r.2.1.val.map (·.val) = (List.range prog.code.length).map (entL prog near S stubs.panic.val) ∧
      r.2.2.1.val = (List.range prog.code.length).map (programOf prog).vInst ∧
      r.2.2.2.val = offL prog near S prog.code.length ⦄ := by
  have hU : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have hell : entry_l.val.length = i.val := by have := congrArg List.length hel; simpa using this
  have hvl : valid.val.length = i.val := by rw [hv]; simp
  have hoff : ∀ j ≤ prog.code.length, offL prog near S j + 4 * maxLen ≤ 2 ^ 44 := by
    intro j hj; have := offL_le prog near S j; simp only [maxLen] at *
    have : 4 * 2 ^ 16 * j ≤ 4 * 2 ^ 16 * 2 ^ 25 := Nat.mul_le_mul_left _ (by omega)
    omega
  unfold compile.layout_loop0
  dsimp only
  split
  · rename_i hlt
    have hlt' : i.val < prog.code.length := by scalar_tac
    step with Refines.JamPvmBlob.v_inst_spec (programOf prog) prog.code prog.mask rfl rfl i as ⟨b, hb⟩
    have hrange : List.range (i.val + 1) = List.range i.val ++ [i.val] := List.range_succ
    split
    · -- a valid start: decode succeeds, the entry is `off`
      rename_i hbt
      have hvi : (programOf prog).vInst i.val = true := hb ▸ hbt
      step with decode_valid prog i hvi as ⟨o, r, ho', hr⟩
      subst ho'
      try simp only [↓reduceIte, bind_ok]
      step with alloc.vec.Vec.push_spec entry_l off (by scalar_tac) as ⟨el2, hel2⟩
      obtain ⟨n, hln, hnb⟩ := len_ok r near
      rw [hln]; simp only [bind_ok]
      have htl : tlen prog near i.val = n.val := by simp [tlen, hr, hln, okOr_ok]
      have hoi := hoff i.val (by omega)
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨off2, hoff2⟩
      try simp only [↓reduceIte, bind_ok]
      step with alloc.vec.Vec.push_spec valid true (by scalar_tac) as ⟨v1, hv1⟩
      step as ⟨i2, hi2⟩
      apply layout_loop0_spec S stubs el2 v1 off2 i2 hn hS (by scalar_tac)
      · rw [hel2, hi2, hrange, List.map_append, List.map_append, hel]
        simp [entL, hvi, ho]
      · rw [hv1, hi2, hrange, List.map_append, hv]; simp [hvi]
      · rw [hoff2, hi4, hi3, hi2, ho]
        simp only [offL, stepL, hvi, ite_true, htl]
        rw [UScalar.cast_val_eq]
        simp [UScalarTy.U64_numBits_eq, maxLen] at hnb ⊢
        omega
    · -- not a valid start: the entry is the panic stub
      rename_i hbf
      have hvi : (programOf prog).vInst i.val = false := by simpa [hb] using hbf
      simp only [bind_ok]
      show (do
        let (stubs1, entry_l2) ←
          if false = true then ok (stubs, entry_l)
          else do
            let entry_l3 ← entry_l.push stubs.panic
            ok (stubs, entry_l3)
        let valid1 ← valid.push false
        let i2 ← i + 1#usize
        compile.layout_loop0 prog.code prog.mask near stubs1 entry_l2 valid1 off i2) ⦃ _ ⦄
      simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc_eq, bind_ok]
      step with alloc.vec.Vec.push_spec entry_l stubs.panic (by scalar_tac) as ⟨el2, hel2⟩
      step with alloc.vec.Vec.push_spec valid false (by scalar_tac) as ⟨v1, hv1⟩
      step as ⟨i2, hi2⟩
      apply layout_loop0_spec S stubs el2 v1 off i2 hn hS (by scalar_tac)
      · rw [hel2, hi2, hrange, List.map_append, List.map_append, hel]
        simp [entL, hvi]
      · rw [hv1, hi2, hrange, List.map_append, hv]; simp [hvi]
      · rw [ho, hi2]; simp [offL, stepL, hvi]
  · rename_i hge
    have hi' : i.val = prog.code.length := by scalar_tac
    simp only [WP.spec_ok, true_and]
    exact ⟨hi' ▸ hel, hi' ▸ hv, hi' ▸ ho⟩
termination_by prog.code.length - i.val
decreasing_by all_goals (simp at *; omega)


/-! ## Loop 1: the charging entries -/

/-- The charging entry of `j`, given the start `T` of the charge sequences and their size `ch`. -/
noncomputable def offC (T ch : Nat) : Nat → Nat
  | 0 => T
  | j + 1 => offC T ch j + (if (programOf prog).vInst j then ch else 0)

/-- The value `entry_c[j]` should have. -/
noncomputable def entC (T ch panic : Nat) (j : Nat) : Nat :=
  if (programOf prog).vInst j then offC prog T ch j else panic

theorem offC_le (T ch j : Nat) : offC prog T ch j ≤ T + ch * j := by
  induction j with
  | zero => simp [offC]
  | succ j ih => simp only [offC]; rw [Nat.mul_succ]; split <;> omega

theorem layout_loop1_spec (T : Nat) (stubs : module.StubOffsets) (entry_c : alloc.vec.Vec U64)
    (valid : alloc.vec.Vec Bool) (off charge : U64) (k : Usize)
    (hn : prog.code.length ≤ 2 ^ 25) (hT : T ≤ 2 ^ 45) (hch : charge.val ≤ 4 * maxLen)
    (hv : valid.val = (List.range prog.code.length).map (programOf prog).vInst)
    (hk : k.val ≤ prog.code.length)
    (hec : entry_c.val.map (·.val) = (List.range k.val).map (entC prog T charge.val stubs.panic.val))
    (ho : off.val = offC prog T charge.val k.val) :
    compile.layout_loop1 stubs entry_c valid off charge k ⦃ r =>
      r.1.val.map (·.val) =
        (List.range prog.code.length).map (entC prog T charge.val stubs.panic.val) ∧
      r.2.val = offC prog T charge.val prog.code.length ⦄ := by
  have hU : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have hecl : entry_c.val.length = k.val := by have := congrArg List.length hec; simpa using this
  have hvl : valid.val.length = prog.code.length := by rw [hv]; simp
  have hoff : ∀ j ≤ prog.code.length, offC prog T charge.val j + charge.val ≤ 2 ^ 46 := by
    intro j hj; have := offC_le prog T charge.val j; simp only [maxLen] at *
    have : charge.val * j ≤ 4 * 2 ^ 16 * 2 ^ 25 :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hrange : List.range (k.val + 1) = List.range k.val ++ [k.val] := List.range_succ
  unfold compile.layout_loop1
  dsimp only
  split
  · have hlt : k.val < prog.code.length := by scalar_tac
    rw [alloc.vec.Vec.index_slice_index]
    apply spec_bind (alloc.vec.Vec.index_usize_spec valid k (by scalar_tac))
    intro b hb
    have hbv : b = (programOf prog).vInst k.val := by simp [hb, hv]
    split
    · rename_i hbt
      have hvi : (programOf prog).vInst k.val = true := hbv ▸ hbt
      have hok := hoff k.val (by omega)
      step with alloc.vec.Vec.push_spec entry_c off (by scalar_tac) as ⟨ec2, hec2⟩
      step as ⟨off2, hoff2⟩
      step as ⟨k1, hk1⟩
      apply layout_loop1_spec T stubs ec2 valid off2 charge k1 hn hT hch hv (by scalar_tac)
      · rw [hec2, hk1, hrange, List.map_append, List.map_append, hec]
        simp [entC, hvi, ho]
      · rw [hoff2, hk1, ho]; simp [offC, hvi]
    · rename_i hbf
      have hvi : (programOf prog).vInst k.val = false := by simpa [hbv] using hbf
      step with alloc.vec.Vec.push_spec entry_c stubs.panic (by scalar_tac) as ⟨ec2, hec2⟩
      step as ⟨k1, hk1⟩
      apply layout_loop1_spec T stubs ec2 valid off charge k1 hn hT hch hv (by scalar_tac)
      · rw [hec2, hk1, hrange, List.map_append, List.map_append, hec]
        simp [entC, hvi]
      · rw [ho, hk1]; simp [offC, hvi]
  · have hk' : k.val = prog.code.length := by scalar_tac
    simp only [WP.spec_ok]
    exact ⟨hk' ▸ hec, hk' ▸ ho⟩
termination_by valid.val.length - k.val
decreasing_by all_goals (simp at *; omega)


/-! ## The whole layout pass -/

/-- The panic stub's offset. -/
noncomputable def panicOff : Nat := (okOr templates.stub_offsets stubsConst).panic.val

/-- Where the templates start: after the stubs. -/
noncomputable def tStart : Nat := 4 * (okOr templates.stubs_len 0#usize).val

/-- The size of one charge sequence in bytes. -/
noncomputable def chSize : Nat := 4 * (okOr (templates.charge_len near) 0#usize).val

theorem layout_spec (hn : prog.code.length ≤ 2 ^ 25) :
    compile.layout prog near ⦃ lay =>
      lay.entry_l.val.map (·.val) =
        (List.range prog.code.length).map (entL prog near tStart panicOff) ∧
      lay.entry_c.val.map (·.val) = (List.range prog.code.length).map
        (entC prog (offL prog near tStart prog.code.length) (chSize near) panicOff) ∧
      lay.size.val = offC prog (offL prog near tStart prog.code.length) (chSize near)
        prog.code.length ⦄ := by
  obtain ⟨s, a, s', hs, ha, hs', hpan, -, -, -⟩ := stub_offsets_dispatch
  obtain ⟨n, a', b, ha', hb, hsl, hnv, hab, hbb⟩ := stubs_len_dispatch
  obtain ⟨c, hc, hcb⟩ := charge_len_ok' near
  have hU : 2 ^ 32 - 1 ≤ U64.max := by scalar_tac
  have hU' : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have hpo : panicOff = s'.panic.val := by simp [panicOff, hs', okOr_ok]
  have hts : tStart = 4 * n.val := by simp [tStart, hsl, okOr_ok]
  have hcs : chSize near = 4 * c.val := by simp [chSize, hc, okOr_ok]
  simp only [maxLen] at hab hbb hcb
  unfold compile.layout
  rw [hs', hsl, hc]
  simp only [bind_ok]
  step as ⟨i1, hi1⟩
  step as ⟨off, hoff⟩
  step as ⟨i3, hi3⟩
  step as ⟨charge, hcharge⟩
  have hoffv : off.val = tStart := by
    rw [hoff, hi1, UScalar.cast_val_eq, hts]; simp [UScalarTy.U64_numBits_eq]; omega
  have hchv : charge.val = chSize near := by
    rw [hcharge, hi3, UScalar.cast_val_eq, hcs]; simp [UScalarTy.U64_numBits_eq]; omega
  step with layout_loop0_spec prog near tStart s' (alloc.vec.Vec.new U64) (alloc.vec.Vec.new Bool)
    off 0#usize hn (by rw [hts]; omega) (by simp) (by simp) (by simp) (by simp [hoffv, offL])
    as ⟨st1, el, vl, off1, hst1, hel, hvl, hoff1⟩
  have hT := offL_le prog near tStart prog.code.length
  subst hst1
  step with layout_loop1_spec prog (offL prog near tStart prog.code.length) st1
    (alloc.vec.Vec.new U64) vl off1 charge 0#usize hn
    (by rw [hts] at hT ⊢; simp only [maxLen] at hT
        have : 4 * 2 ^ 16 * prog.code.length ≤ 4 * 2 ^ 16 * 2 ^ 25 := Nat.mul_le_mul_left _ hn
        omega)
    (by rw [hchv, hcs]; simp only [maxLen]; omega) hvl (by simp) (by simp) (by simp [hoff1, offC])
    as ⟨ec, sz, hec, hsz⟩
  refine ⟨by rw [hel, hpo], ?_, ?_⟩
  · rw [hec, hchv, hpo]
  · rw [hsz, hchv]

end Refines.JamRecompArm64.Lay
