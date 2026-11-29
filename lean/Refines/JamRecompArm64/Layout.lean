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

end Refines.JamRecompArm64.Lay
