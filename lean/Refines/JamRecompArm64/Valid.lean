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


/-! ## Entries -/

theorem abs_inj (b : Bases) {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : abs b x = abs b y) :
    x = y := by
  have := congrArg (fun a => (a - b.codeBase).toNat) h
  simp only [abs_sub b x hx, abs_sub b y hy] at this; exact this

theorem ELof_getD (k : Nat) : (ELof prog near).getD k panicOff =
    if k < prog.code.length ∧ (programOf prog).vInst k then offL prog near tStart k else panicOff := by
  unfold ELof entL
  by_cases hk : k < prog.code.length
  · simp [hk, List.getD_eq_getElem?_getD]
  · simp [hk, List.getD_eq_getElem?_getD]

theorem ECof_getD (k : Nat) : (ECof prog near).getD k panicOff =
    if k < prog.code.length ∧ (programOf prog).vInst k then
      offC prog (TTof prog near) (chSize near) k else panicOff := by
  unfold ECof entC
  by_cases hk : k < prog.code.length
  · simp [hk, List.getD_eq_getElem?_getD]
  · simp [hk, List.getD_eq_getElem?_getD]

theorem entryVal_eq (ch : Bool) (k : Nat) :
    entryVal (ELof prog near) (ECof prog near) ch k panicOff =
      if ch then (ELof prog near).getD k panicOff else (ECof prog near).getD k panicOff := by
  unfold entryVal
  have h1 : (ELof prog near).length = prog.code.length := by simp [ELof]
  have h2 : (ECof prog near).length = prog.code.length := by simp [ECof]
  by_cases hk : k < prog.code.length
  · cases ch <;> simp [h1, hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem,
      show k < (ECof prog near).length by omega]
  · cases ch <;> simp [h1, hk, List.getD_eq_getElem?_getD, List.getElem?_eq_none,
      show (ECof prog near).length ≤ k by omega, show (ELof prog near).length ≤ k by omega]


/-! ## Order and alignment of the offsets -/

theorem rins_of_vInst (hU : Usize.max = 2 ^ 64 - 1) (hn : prog.code.length ≤ 2 ^ 25) {j : Nat}
    (hj : j < prog.code.length) (hv : (programOf prog).vInst j = true) :
    ∃ r, rins prog j = some r := by
  have hjv : (⟨BitVec.ofNat _ j⟩ : Usize).val = j := by
    simp [UScalar.val]; apply Nat.mod_eq_of_lt
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
  obtain ⟨o, -, r, -, hr⟩ := spec_eq_ok (decode_valid prog ⟨BitVec.ofNat _ j⟩ (by rw [hjv]; exact hv))
  exact ⟨r, by rw [← hjv]; exact hr⟩

theorem stepL_pos (hU : Usize.max = 2 ^ 64 - 1) (hn : prog.code.length ≤ 2 ^ 25) {j : Nat}
    (hj : j < prog.code.length) (hv : (programOf prog).vInst j = true) :
    4 ≤ stepL prog near j := by
  obtain ⟨r, hr⟩ := rins_of_vInst hU hn hj hv
  obtain ⟨n, hn', -⟩ := len_ok r near
  have := len_pos r near n hn'
  simp [stepL, hv, tlen, hr, hn', okOr_ok]; omega

theorem stepL_dvd (j : Nat) : stepL prog near j % 4 = 0 := by
  unfold stepL; split <;> omega

theorem chSize_pos (near : Bool) : 4 ≤ chSize near ∧ chSize near % 4 = 0 := by
  obtain ⟨c, hc, -⟩ := charge_len_ok' near
  have := charge_len_pos near c hc
  simp only [chSize, hc, okOr_ok]; omega

theorem offL_dvd (j : Nat) : offL prog near tStart j % 4 = 0 := by
  induction j with
  | zero => simp [offL]; exact stubsR_facts.2.2.2.2.1
  | succ j ih => simp only [offL]; have := stepL_dvd (prog := prog) (near := near) j; omega

theorem offC_dvd (T : Nat) (hT : T % 4 = 0) (j : Nat) : offC prog T (chSize near) j % 4 = 0 := by
  induction j with
  | zero => simp [offC, hT]
  | succ j ih =>
    simp only [offC]; have := (chSize_pos near).2; split <;> omega

theorem offL_lt (hU : Usize.max = 2 ^ 64 - 1) (hn : prog.code.length ≤ 2 ^ 25) {i j : Nat}
    (hij : i < j) (hi : i < prog.code.length) (hv : (programOf prog).vInst i = true) :
    offL prog near tStart i + 4 ≤ offL prog near tStart j := by
  have h1 := stepL_pos (near := near) hU hn hi hv
  have h2 := offL_mono prog near tStart (Nat.succ_le_of_lt hij)
  simp only [offL] at h2; omega

theorem offC_lt {i j : Nat} (T : Nat) (hij : i < j) (hv : (programOf prog).vInst i = true) :
    offC prog T (chSize near) i + 4 ≤ offC prog T (chSize near) j := by
  have h1 := (chSize_pos near).1
  have h2 := offC_mono prog T (chSize near) (Nat.succ_le_of_lt hij)
  simp only [offC, hv, ite_true] at h2; omega

theorem TT_le_offC (j : Nat) : TTof prog near ≤ offC prog (TTof prog near) (chSize near) j := by
  have := offC_mono prog (TTof prog near) (chSize near) (Nat.zero_le j); simpa [offC] using this


/-! ## The theorem for a valid program -/

/-- What the compiled module and its placement satisfy (the hypotheses of `layoutSpec_valid`). -/
structure Compiled (p : ByteArray) (prog : jam_pvm.program.Program) (lay : compile.Layout)
    (near : Bool) (m : module.Module) (b : Bases) : Prop where
  hlay : LayOK prog lay near
  parse : PVM.Blob.parse? p = some (programOf prog)
  vblob : (programOf prog).vBlob = true
  code : m.code.val.map (·.bv) =
    bytesOf (okOr (templates.emit_stubs near) emptyVec) ++ Tall prog lay near ++ Call prog lay near
  el : m.entry_l = lay.entry_l
  ec : m.entry_c = lay.entry_c
  stubs : m.stubs = stubsR
  djump : m.djump.val.map (·.val) = (List.range prog.jump_table.length).map (fun k =>
    djVal (programOf prog) (ELof prog near) (ECof prog near) stubsR.panic.val
      (prog.jump_table.val.getD k 0#u32).val)
  near : nearOf (place (moduleOf m) b) = near
  bases : BasesOK (moduleOf m) b

variable {p : ByteArray} {m : module.Module} {b : Bases}

theorem Compiled.mEL (h : Compiled p prog lay near m b) : (moduleOf m).entryL = ELof prog near := by
  simp [moduleOf, h.el, ← h.hlay.hl]

theorem Compiled.mEC (h : Compiled p prog lay near m b) : (moduleOf m).entryC = ECof prog near := by
  simp [moduleOf, h.ec, ← h.hlay.hc]

theorem Compiled.mpanic (h : Compiled p prog lay near m b) : (moduleOf m).stubs.panic = panicOff := by
  simp [moduleOf, stubsOf, h.stubs, panicOff, stubsR]

theorem Compiled.entryL (h : Compiled p prog lay near m b) (k : Nat) :
    (place (moduleOf m) b).entryL k = abs b ((ELof prog near).getD k panicOff) := by
  simp only [place, h.mEL, h.mpanic]

theorem Compiled.entryC (h : Compiled p prog lay near m b) (k : Nat) :
    (place (moduleOf m) b).entryC k = abs b ((ECof prog near).getD k panicOff) := by
  simp only [place, h.mEC, h.mpanic]

theorem Compiled.entry (h : Compiled p prog lay near m b) (ch : Bool) (k : Nat) :
    (place (moduleOf m) b).entry ch k =
      abs b (entryVal (ELof prog near) (ECof prog near) ch k panicOff) := by
  rw [entryVal_eq]; cases ch <;> simp [Layout.entry, h.entryL, h.entryC]

theorem Compiled.codeEq (h : Compiled p prog lay near m b) : (place (moduleOf m) b).code =
    bytesOf (okOr (templates.emit_stubs near) emptyVec) ++ Tall prog lay near ++ Call prog lay near := by
  simp [place, moduleOf, h.code]

theorem Compiled.codeLen (h : Compiled p prog lay near m b) : (place (moduleOf m) b).code.length =
    offC prog (TTof prog near) (chSize near) prog.code.length := by
  rw [h.codeEq]; exact h.hlay.code_len _ (by rw [bytesOf_length, emit_stubs_len])

theorem Compiled.codeLen_lt (h : Compiled p prog lay near m b) :
    offC prog (TTof prog near) (chSize near) prog.code.length < 2 ^ 50 := by
  have h1 := offC_le prog (TTof prog near) (chSize near) prog.code.length
  have h2 := offL_le prog near tStart prog.code.length
  have h3 := (chSize_le near)
  have h4 := stubsR_facts.2.2.2.2.2
  have hn := h.hlay.hn
  unfold TTof at *; simp only [maxLen] at *
  have : chSize near * prog.code.length ≤ 4 * 65536 * 2 ^ 25 := Nat.mul_le_mul h3 hn
  have : 4 * 65536 * prog.code.length ≤ 4 * 65536 * 2 ^ 25 := Nat.mul_le_mul_left _ hn
  omega

theorem Compiled.deblob (h : Compiled p prog lay near m b) (i : Nat) :
    PVM.deblob p i = if (programOf prog).vInst i then some (programOf prog) else none := by
  unfold PVM.deblob; rw [h.parse]; simp [h.vblob]

theorem Compiled.valid (h : Compiled p prog lay near m b) {i : Nat} {P : PVM.Program}
    (hi : PVM.deblob p i = some P) :
    P = programOf prog ∧ (programOf prog).vInst i = true ∧ i < prog.code.length := by
  rw [h.deblob] at hi
  cases hv : (programOf prog).vInst i
  · simp [hv] at hi
  · simp [hv] at hi
    refine ⟨hi.symm, rfl, ?_⟩
    have := Spec.Recomp.lt_of_vInst hv; simpa using this

theorem Compiled.djumpFor (h : Compiled p prog lay near m b) :
    DjumpTableFor (place (moduleOf m) b) (arm64Backend.panicStub (place (moduleOf m) b))
      (programOf prog) := by
  have hpd := panicStub_eq b (moduleOf m) h.mpanic
  have hdj : (place (moduleOf m) b).djumpTable = (List.range prog.jump_table.length).map (fun k =>
      abs b (djVal (programOf prog) (ELof prog near) (ECof prog near) stubsR.panic.val
        (prog.jump_table.val.getD k 0#u32).val)) := by
    simp only [place, moduleOf]
    rw [h.djump, List.map_map]; rfl
  have hsz : (programOf prog).jumpTable.size = prog.jump_table.length := by simp [programOf]
  refine ⟨by rw [hdj, hsz]; simp, fun k hk => ?_⟩
  have hk' : k < prog.jump_table.length := by rw [hdj] at hk; simpa using hk
  have hget : (programOf prog).jumpTable.getD k 0 = (prog.jump_table.val.getD k 0#u32).val := by
    simp [programOf, Array.getD, hk', List.getD_eq_getElem?_getD, Slice.length]
  simp only [hdj, List.getElem_map, List.getElem_range, hget, djVal]
  split
  · rw [h.entryC]
    have := entryVal_eq (prog := prog) (near := near) false ((prog.jump_table.val.getD k 0#u32).val)
    simp only [Bool.false_eq_true, ite_false] at this
    rw [← this]; rfl
  · rw [hpd, h.mpanic]; rfl

theorem rustInstr_spec {ins : PVM.Instr} {r : jam_pvm.instr.Instr} (h : rustInstr ins = some r) :
    Instr.toLean r = ins := by
  unfold rustInstr at h
  split at h
  · rename_i hex; obtain rfl := Option.some.inj h; exact Classical.choose_spec hex
  · cases h

theorem decode_of_rins {i : Nat} {r : jam_pvm.instr.Instr} (h : rins prog i = some r) :
    (programOf prog).decode i = some (Instr.toLean r) := by
  unfold rins at h
  cases hd : (programOf prog).decode i with
  | none => rw [hd] at h; cases h
  | some ins => rw [hd] at h; simp only [Option.bind_some] at h; rw [rustInstr_spec h]

theorem off_abs (L : Layout) (b : Bases) (hb : L.codeBase = b.codeBase) {x : Nat} (hx : x < 2 ^ 64) :
    (off L (abs b x)).val = x := by
  show (abs b x - L.codeBase).toNat = x
  rw [hb]; exact abs_sub b x hx

theorem Compiled.djLen (h : Compiled p prog lay near m b) :
    (place (moduleOf m) b).djumpTable.length = prog.jump_table.length := by
  have := congrArg List.length h.djump
  simp only [List.length_map, List.length_range] at this
  simp [place, moduleOf, this]

theorem Compiled.entL_lt (h : Compiled p prog lay near m b) (k : Nat) :
    (ELof prog near).getD k panicOff < 2 ^ 50 ∧ (ECof prog near).getD k panicOff < 2 ^ 50 := by
  have hZ := h.codeLen_lt
  have hTT := TT_le_offC (prog := prog) (near := near) prog.code.length
  have hTTdef : TTof prog near = offL prog near tStart prog.code.length := rfl
  have hplt := stubsR_facts.2.2.1
  have hts := tStart_le_offL (prog := prog) (near := near) prog.code.length
  have hpo : panicOff = stubsR.panic.val := rfl
  rw [ELof_getD, ECof_getD]
  constructor
  · split
    · rename_i hk
      have := offL_mono prog near tStart (Nat.le_of_lt hk.1); omega
    · omega
  · split
    · rename_i hk
      have := offC_lt (near := near) (TTof prog near) hk.1 hk.2; omega
    · omega

theorem Compiled.entryVal_lt (h : Compiled p prog lay near m b) (ch : Bool) (k : Nat) :
    entryVal (ELof prog near) (ECof prog near) ch k panicOff < 2 ^ 50 := by
  rw [entryVal_eq]; have := h.entL_lt k; split <;> omega

theorem Compiled.targetVal_lt (h : Compiled p prog lay near m b) (i : Nat) (ins : PVM.Instr) :
    targetVal (programOf prog) (ELof prog near) (ECof prog near) i ins panicOff < 2 ^ 50 := by
  have hplt := stubsR_facts.2.2.1
  have hZ := h.codeLen_lt
  have hTT := TT_le_offC (prog := prog) (near := near) prog.code.length
  have hts := tStart_le_offL (prog := prog) (near := near) prog.code.length
  have hTTdef : TTof prog near = offL prog near tStart prog.code.length := rfl
  have hpo : panicOff = stubsR.panic.val := rfl
  unfold targetVal
  split
  · omega
  · split
    · exact h.entryVal_lt false _
    · omega

theorem staticResolve_cont {P : PVM.Program} {i : Nat} {ins : PVM.Instr} {r : PVM.Status × Nat}
    (h : staticResolve P i ins = some r) (hc : r.1 = .cont) : P.isBlockStart r.2 = true := by
  unfold staticResolve at h
  split at h <;> (try cases h)
  all_goals first
    | with_reducible exact Spec.Recomp.sjump_cont hc
    | with_reducible exact Spec.Recomp.branch_cont hc

theorem offL_skip {i j : Nat} (hij : i < j)
    (hk : ∀ k, i < k → k < j → (programOf prog).vInst k = false) :
    offL prog near tStart j = offL prog near tStart i + stepL prog near i := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with h | rfl
    · simp only [offL]
      rw [ih h (fun k h1 h2 => hk k h1 (by omega))]
      simp [stepL, hk j h (by omega)]
    · rfl

theorem layoutSpec_valid (h : Compiled p prog lay near m b) :
    LayoutSpec (place (moduleOf m) b) arm64Backend p := by
  obtain ⟨hcall, hp4, hplt, h4, hts4, htsb⟩ := stubsR_facts
  have hZ := h.codeLen_lt
  have hlen := h.codeLen
  have hTT := TT_le_offC (prog := prog) (near := near) prog.code.length
  have hts := tStart_le_offL (prog := prog) (near := near) prog.code.length
  have hpanic : panicOff = stubsR.panic.val := rfl
  have hTTdef : TTof prog near = offL prog near tStart prog.code.length := rfl
  have hpd := panicStub_eq b (moduleOf m) h.mpanic
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h.bases.2, h.bases.1⟩
  · -- the stubs
    have hst : arm64Backend.stubs (place (moduleOf m) b) =
        bytesOf (okOr (templates.emit_stubs near) emptyVec) := by
      show bytesOf (okOr (templates.emit_stubs (nearOf _)) emptyVec) = _; rw [h.near]
    refine ⟨0, by simp [arm64Backend, place], ?_, ?_⟩
    · rw [hst, h.codeEq]; simp
    · rw [hst, h.codeEq, List.drop_zero, List.append_assoc, List.take_left]
  · -- 4-aligned stub base
    simp only [Layout.InCode, arm64Backend, place, BitVec.sub_self, BitVec.toNat_zero]
    refine ⟨?_, by simp⟩
    show 0 < (place (moduleOf m) b).code.length
    rw [hlen]; unfold TTof at hTT ⊢; omega
  · simp [place, arm64Backend, abs, moduleOf, stubsOf, h.stubs, hcall]
  · -- invalid indices
    intro i hi
    rw [h.deblob] at hi
    have hv : (programOf prog).vInst i = false := by
      cases hv : (programOf prog).vInst i <;> simp_all
    refine ⟨?_, ?_⟩
    · rw [h.entryL, ELof_getD, hpd, h.mpanic]; simp [hv]
    · rw [h.entryC, ECof_getD, hpd, h.mpanic]; simp [hv]
  · -- valid indices
    sorry
  · -- the djump table
    intro P hP _
    rw [h.parse] at hP; obtain rfl := Option.some.inj hP
    exact h.djumpFor
  · -- distinct entries
    intro i j P Q hi hj
    obtain ⟨-, hvi, hin⟩ := h.valid hi
    obtain ⟨-, hvj, hjn⟩ := h.valid hj
    have hU := h.hlay.hU; have hn := h.hlay.hn
    have hLi : offL prog near tStart i < 2 ^ 50 := by
      have := offL_lt (near := near) hU hn hin hin hvi; omega
    have hLj : offL prog near tStart j < 2 ^ 50 := by
      have := offL_lt (near := near) hU hn hjn hjn hvj; omega
    have hCi : offC prog (TTof prog near) (chSize near) i < 2 ^ 50 := by
      have := offC_lt (near := near) (TTof prog near) hin hvi; omega
    have hCj : offC prog (TTof prog near) (chSize near) j < 2 ^ 50 := by
      have := offC_lt (near := near) (TTof prog near) hjn hvj; omega
    rw [h.entryL, h.entryL, h.entryC, h.entryC, ELof_getD, ELof_getD, ECof_getD, ECof_getD]
    simp only [hin, hjn, hvi, hvj, and_self, ite_true]
    refine ⟨fun he => ?_, fun he => ?_, fun he => ?_⟩
    · have := abs_inj b (by omega) (by omega) he
      rcases Nat.lt_trichotomy i j with hl | hl | hl
      · have := offL_lt (near := near) hU hn hl hin hvi; omega
      · exact hl
      · have := offL_lt (near := near) hU hn hl hjn hvj; omega
    · have := abs_inj b (by omega) (by omega) he
      rcases Nat.lt_trichotomy i j with hl | hl | hl
      · have := offC_lt (near := near) (TTof prog near) hl hvi; omega
      · exact hl
      · have := offC_lt (near := near) (TTof prog near) hl hvj; omega
    · have := abs_inj b (by omega) (by omega) he
      have h1 := offL_lt (near := near) hU hn hin hin hvi
      have h2 := TT_le_offC (prog := prog) (near := near) j
      omega

end Refines.JamRecompArm64.Lay
