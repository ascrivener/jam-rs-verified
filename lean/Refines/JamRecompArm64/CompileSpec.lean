import Refines.JamRecompArm64.Valid
import Refines.JamPvm.Exec
import Spec.JamPvm.PsiH

/-! # `compile_spec`: the compiler's theorem

`compile` parses the blob and checks 𝔳_blob. If either fails it returns the stubs-only module
(`layoutSpec_stubs_only`). Otherwise it lays the program out with the short branch forms and keeps
that layout when the code fits in `NEAR_LIMIT` = 2^20 bytes, else it lays it out again with the
long forms. Either way the module satisfies `Compiled` with `nearOf` equal to the layout's `near`
(the long forms are never shorter: `len_mono`, `charge_len_mono`), so `layoutSpec_valid` applies. -/

namespace Refines.JamRecompArm64.Lay

open Aeneas Aeneas.Std Result WP jam_recomp_arm64 Bridge.Pvm Bridge.Recomp RecompilerCore

/-! ## The long forms are never shorter -/

theorem tlen_near_le (prog : jam_pvm.program.Program) (j : Nat) :
    tlen prog true j ≤ tlen prog false j := by
  unfold tlen
  split
  · rename_i r _
    obtain ⟨a, ha, -⟩ := len_ok r true
    obtain ⟨c, hc, -⟩ := len_ok r false
    rw [ha, hc, okOr_ok, okOr_ok]; exact len_mono r a c ha hc
  · exact Nat.le_refl _

theorem offL_near_le (prog : jam_pvm.program.Program) (S j : Nat) :
    offL prog true S j ≤ offL prog false S j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    simp only [offL, stepL]
    have := tlen_near_le prog j
    split <;> omega

theorem chSize_near_le : chSize true ≤ chSize false := by
  obtain ⟨a, ha, -⟩ := charge_len_ok' true
  obtain ⟨c, hc, -⟩ := charge_len_ok' false
  have := charge_len_mono a c ha hc
  simp only [chSize, ha, hc, okOr_ok]; omega

theorem offC_le_of_le (prog : jam_pvm.program.Program) {T T' ch ch' : Nat} (hT : T ≤ T')
    (hch : ch ≤ ch') (j : Nat) : offC prog T ch j ≤ offC prog T' ch' j := by
  induction j with
  | zero => exact hT
  | succ j ih => simp only [offC]; split <;> omega

theorem size_near_le (prog : jam_pvm.program.Program) :
    offC prog (TTof prog true) (chSize true) prog.code.length ≤
      offC prog (TTof prog false) (chSize false) prog.code.length :=
  offC_le_of_le prog (offL_near_le prog tStart _) chSize_near_le _

/-! ## Assembling `Compiled` -/

theorem place_code_len {prog : jam_pvm.program.Program} {lay : compile.Layout} {near : Bool}
    {m : module.Module} (b : Bases) (hlay : LayOK prog lay near)
    (hcode : m.code.val.map (·.bv) =
      bytesOf (okOr (templates.emit_stubs near) emptyVec) ++ Tall prog lay near ++ Call prog lay near) :
    (place (moduleOf m) b).code.length = offC prog (TTof prog near) (chSize near) prog.code.length := by
  have : (place (moduleOf m) b).code =
      bytesOf (okOr (templates.emit_stubs near) emptyVec) ++ Tall prog lay near ++ Call prog lay near := by
    simp [place, moduleOf, hcode]
  rw [this]; exact hlay.code_len _ (by rw [bytesOf_length, emit_stubs_len])

/-- One branch of `compile` for a valid program: lay out with `near`, emit, and the result is
    laid out per `LayoutSpec` whenever `nearOf` of the code size is `near`. -/
theorem emit_branch (blob : Slice U8) (prog : jam_pvm.program.Program) (near : Bool)
    (hU : Usize.max = 2 ^ 64 - 1) (hn : prog.code.length ≤ 2 ^ 25)
    (hparse : PVM.Blob.parse? (Bridge.Pvm.byteArray blob) = some (programOf prog))
    (hvb : (programOf prog).vBlob = true) (lay : compile.Layout)
    (hl : lay.entry_l.val.map (·.val) = ELof prog near)
    (hc : lay.entry_c.val.map (·.val) = ECof prog near)
    (hnear : decide (offC prog (TTof prog near) (chSize near) prog.code.length ≤ 2 ^ 20) = near) :
    compile.emit_all prog lay near ⦃ m => ∀ b, BasesOK (moduleOf m) b →
      LayoutSpec (place (moduleOf m) b) arm64Backend (Bridge.Pvm.byteArray blob) ⦄ := by
  have hlay : LayOK prog lay near := ⟨hl, hc, hU, hn⟩
  apply spec_mono (emit_all_spec prog lay near _ _ hl hc hlay.hlen hlay.hEL hU hn)
  rintro m ⟨hcode, hel, hec, hst, hdj⟩ b hb
  have hcode' : m.code.val.map (·.bv) =
      bytesOf (okOr (templates.emit_stubs near) emptyVec) ++ Tall prog lay near ++ Call prog lay near :=
    hcode
  refine layoutSpec_valid (p := Bridge.Pvm.byteArray blob) (prog := prog) (lay := lay) (near := near)
    ⟨hlay, hparse, hvb, hcode', hel, hec, hst, hdj, ?_, hb⟩
  unfold nearOf
  rw [place_code_len b hlay hcode', hnear]

/-! ## The theorem -/

theorem near_limit_spec : compile.NEAR_LIMIT ⦃ v => v.val = 2 ^ 20 ⦄ := by
  unfold compile.NEAR_LIMIT
  step as ⟨v, hv⟩
  rw [hv]; simp [U64.size, U64.numBits]

/-- **`compile_spec`**: for every blob, on a 64-bit target, `compile` returns (without panicking)
    a module that, placed at any bases the runtime accepts, is laid out as the recompiler core
    requires for the ARM64 backend. -/
theorem compile_spec : CompileSpec := by
  intro blob h64
  have hU := usize_max_eq h64
  unfold compile.compile
  step with Refines.JamPvmBlob.parse_spec blob as ⟨o, ho⟩
  cases o with
  | none =>
    simp only []
    apply spec_mono (stubs_only_spec hU)
    rintro m ⟨hcode, hl, hc, hd, hs⟩ b hb
    exact layoutSpec_stubs_only _ m b (fun P hP => by rw [← ho] at hP; cases hP) hcode hl hc hd hs hb
  | some pb =>
    dsimp only
    step with Refines.JamPvm.as_program_spec as ⟨prog, h1, h2, h3⟩
    have hP := Refines.JamPvm.programOf_as_program prog pb h1 h2 h3
    have hparse : PVM.Blob.parse? (Bridge.Pvm.byteArray blob) = some (programOf prog) := by
      rw [← ho, hP]; rfl
    have hn : prog.code.length ≤ 2 ^ 25 := by
      have := Spec.Pvm.PsiH.parse_code_le hparse; simpa using this
    step with Refines.JamPvmBlob.v_blob_spec (programOf prog) prog.code prog.mask rfl rfl as ⟨vb, hvb⟩
    split
    · rename_i hvb1
      have hvB : (programOf prog).vBlob = true := by rw [← hvb, hvb1]
      step with layout_spec (prog := prog) (near := true) hn as ⟨lay, hl, hc, hsz⟩
      step with near_limit_spec as ⟨lim, hlimv⟩
      split
      · rename_i hle
        exact emit_branch blob prog true hU hn hparse hvB lay hl hc (by
          have : lay.size.val ≤ lim.val := by scalar_tac
          unfold TTof; rw [← hsz]; simp; omega)
      · rename_i hgt
        step with layout_spec (prog := prog) (near := false) hn as ⟨far, hfl, hfc, _⟩
        exact emit_branch blob prog false hU hn hparse hvB far hfl hfc (by
          have : lim.val < lay.size.val := by scalar_tac
          have := size_near_le prog
          unfold TTof at *; rw [← hsz] at *; simp only [decide_eq_false_iff_not, Nat.not_le]; omega)
    · rename_i hvb1
      apply spec_mono (stubs_only_spec hU)
      rintro m ⟨hcode, hl, hc, hd, hs⟩ b hb
      exact layoutSpec_stubs_only _ m b (fun P hP' => by
        rw [hparse] at hP'; cases hP'; rw [← hvb]; simpa using hvb1) hcode hl hc hd hs hb

/-- **`compile_total`** (corollary of `compile_spec`): on a 64-bit target, `compile` returns a
    module for every blob; it never panics or fails. -/
theorem compile_total (blob : Slice U8) (h64 : 2 ^ 32 < Usize.max) :
    ∃ m, compile.compile blob = ok m := by
  obtain ⟨m, hm, -⟩ := spec_eq_ok (compile_spec blob h64)
  exact ⟨m, hm⟩

/-- The compiled code is a whole number of 4-byte instructions. -/
theorem compile_code4 (blob : Slice U8) (h64 : 2 ^ 32 < Usize.max) :
    compile.compile blob ⦃ m => (moduleOf m).code.length % 4 = 0 ⦄ := by
  have hU := usize_max_eq h64
  have stubs4 : ∀ m : module.Module, m.code.val.map (·.bv) = bytesOf (okOr (templates.emit_stubs true) emptyVec) →
      (moduleOf m).code.length % 4 = 0 := by
    intro m hcode
    have : (moduleOf m).code = bytesOf (okOr (templates.emit_stubs true) emptyVec) := by
      simp [moduleOf, hcode]
    rw [this, bytesOf_length]; omega
  have emit4 : ∀ (prog : jam_pvm.program.Program) (near : Bool) (lay : compile.Layout),
      lay.entry_l.val.map (·.val) = ELof prog near → lay.entry_c.val.map (·.val) = ECof prog near →
      prog.code.length ≤ 2 ^ 25 →
      compile.emit_all prog lay near ⦃ m => (moduleOf m).code.length % 4 = 0 ⦄ := by
    intro prog near lay hl hc hn
    have hlay : LayOK prog lay near := ⟨hl, hc, hU, hn⟩
    apply spec_mono (emit_all_spec prog lay near _ _ hl hc hlay.hlen hlay.hEL hU hn)
    rintro m ⟨hcode, -⟩
    have hb : Bases := ⟨0, 0, 0, 0, 0, 0⟩
    rw [show (moduleOf m).code = (place (moduleOf m) hb).code from rfl, place_code_len hb hlay hcode]
    exact offC_dvd _ TT_dvd _
  unfold compile.compile
  step with Refines.JamPvmBlob.parse_spec blob as ⟨o, ho⟩
  cases o with
  | none =>
    simp only []
    apply spec_mono (stubs_only_spec hU)
    rintro m ⟨hcode, -⟩; exact stubs4 m hcode
  | some pb =>
    dsimp only
    step with Refines.JamPvm.as_program_spec as ⟨prog, h1, h2, h3⟩
    have hP := Refines.JamPvm.programOf_as_program prog pb h1 h2 h3
    have hparse : PVM.Blob.parse? (Bridge.Pvm.byteArray blob) = some (programOf prog) := by
      rw [← ho, hP]; rfl
    have hn : prog.code.length ≤ 2 ^ 25 := by
      have := Spec.Pvm.PsiH.parse_code_le hparse; simpa using this
    step with Refines.JamPvmBlob.v_blob_spec (programOf prog) prog.code prog.mask rfl rfl as ⟨vb, hvb⟩
    split
    · step with layout_spec (prog := prog) (near := true) hn as ⟨lay, hl, hc, hsz⟩
      step with near_limit_spec as ⟨lim, hlimv⟩
      split
      · exact emit4 prog true lay hl hc hn
      · step with layout_spec (prog := prog) (near := false) hn as ⟨far, hfl, hfc, _⟩
        exact emit4 prog false far hfl hfc hn
    · apply spec_mono (stubs_only_spec hU)
      rintro m ⟨hcode, -⟩; exact stubs4 m hcode

/-- **`compile_size`**: the compiled code is under 2^51 bytes and the djump table has at most
    2^24 entries (deblob's bounds 𝖹_C = 2^25 octets and 𝖹_J = 2^24 entries, times the largest
    template). The runtime's trusted clause speaks only about modules this small (`ModOK`). -/
theorem compile_size (blob : Slice U8) (h64 : 2 ^ 32 < Usize.max) :
    compile.compile blob ⦃ m => (moduleOf m).code.length < 2 ^ 51 ∧ (moduleOf m).djump.length ≤ 2 ^ 24 ⦄ := by
  have hU := usize_max_eq h64
  have stubsS : ∀ m : module.Module, m.code.val.map (·.bv) = bytesOf (okOr (templates.emit_stubs true) emptyVec) →
      m.djump.val = [] → (moduleOf m).code.length < 2 ^ 51 ∧ (moduleOf m).djump.length ≤ 2 ^ 24 := by
    intro m hcode hdj
    have : (moduleOf m).code = bytesOf (okOr (templates.emit_stubs true) emptyVec) := by
      simp [moduleOf, hcode]
    have hd : (moduleOf m).djump = [] := by simp [moduleOf, hdj]
    rw [this, bytesOf_length, hd]
    have := emit_stubs_len (near := true)
    have h4 := stubsR_facts.2.2.2.2.2
    simp only [maxLen, List.length_nil] at *; constructor <;> omega
  have emitS : ∀ (prog : jam_pvm.program.Program) (near : Bool) (lay : compile.Layout),
      lay.entry_l.val.map (·.val) = ELof prog near → lay.entry_c.val.map (·.val) = ECof prog near →
      prog.code.length ≤ 2 ^ 25 → prog.jump_table.length ≤ 2 ^ 24 →
      compile.emit_all prog lay near ⦃ m => (moduleOf m).code.length < 2 ^ 51 ∧
        (moduleOf m).djump.length ≤ 2 ^ 24 ⦄ := by
    intro prog near lay hl hc hn hj
    have hlay : LayOK prog lay near := ⟨hl, hc, hU, hn⟩
    apply spec_mono (emit_all_spec prog lay near _ _ hl hc hlay.hlen hlay.hEL hU hn)
    rintro m ⟨hcode, -, -, -, hdj⟩
    have hb : Bases := ⟨0, 0, 0, 0, 0, 0⟩
    constructor
    · rw [show (moduleOf m).code = (place (moduleOf m) hb).code from rfl, place_code_len hb hlay hcode]
      have h1 := offC_le prog (TTof prog near) (chSize near) prog.code.length
      have h2 := offL_le prog near tStart prog.code.length
      have h3 := (chSize_le near)
      have h4 := stubsR_facts.2.2.2.2.2
      unfold TTof at *; simp only [maxLen] at *
      have : chSize near * prog.code.length ≤ 4 * 65536 * 2 ^ 25 := Nat.mul_le_mul h3 hn
      have : 4 * 65536 * prog.code.length ≤ 4 * 65536 * 2 ^ 25 := Nat.mul_le_mul_left _ hn
      omega
    · have := congrArg List.length hdj
      simp only [List.length_map, List.length_range] at this
      simp only [moduleOf, List.length_map]
      omega
  unfold compile.compile
  step with Refines.JamPvmBlob.parse_spec blob as ⟨o, ho⟩
  cases o with
  | none =>
    simp only []
    apply spec_mono (stubs_only_spec hU)
    rintro m ⟨hcode, -, -, hdj, -⟩; exact stubsS m hcode hdj
  | some pb =>
    dsimp only
    step with Refines.JamPvm.as_program_spec as ⟨prog, h1, h2, h3⟩
    have hP := Refines.JamPvm.programOf_as_program prog pb h1 h2 h3
    have hparse : PVM.Blob.parse? (Bridge.Pvm.byteArray blob) = some (programOf prog) := by
      rw [← ho, hP]; rfl
    have hn : prog.code.length ≤ 2 ^ 25 := by
      have := Spec.Pvm.PsiH.parse_code_le hparse; simpa using this
    have hj : prog.jump_table.length ≤ 2 ^ 24 := by
      have := Spec.Pvm.PsiH.parse_jump_le hparse; simpa [programOf] using this
    step with Refines.JamPvmBlob.v_blob_spec (programOf prog) prog.code prog.mask rfl rfl as ⟨vb, hvb⟩
    split
    · step with layout_spec (prog := prog) (near := true) hn as ⟨lay, hl, hc, hsz⟩
      step with near_limit_spec as ⟨lim, hlimv⟩
      split
      · exact emitS prog true lay hl hc hn hj
      · step with layout_spec (prog := prog) (near := false) hn as ⟨far, hfl, hfc, _⟩
        exact emitS prog false far hfl hfc hn hj
    · apply spec_mono (stubs_only_spec hU)
      rintro m ⟨hcode, -, -, hdj, -⟩; exact stubsS m hcode hdj

end Refines.JamRecompArm64.Lay
