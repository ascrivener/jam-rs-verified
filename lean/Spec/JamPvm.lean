import PVM.Instr

/-! # Characterisations of jam-lean's PVM (GP v0.8.1 Appendix A)

The refinement proofs in `Refines/JamPvm.lean` use only the lemmas here, never jam-lean's
definitions directly. Each lemma is a paper-level statement of what a function computes. -/

namespace Spec.Pvm

open PVM

/-! ## Sign extension $\mathcal{X}_n$ (GP eq. `signedextension`) -/

/-- $\mathcal{X}_0(x) = 0$. -/
theorem sext_zero (x : Nat) : Num.sext 0 x = 0 := by simp [Num.sext, Nat.mod_one]

/-- For $1 \le n$, with $m = x \bmod 2^{8n}$: $\mathcal{X}_n(x) = m$ if $m < 2^{8n-1}$, otherwise
    $m + 2^{64} - 2^{8n}$. -/
theorem sext_pos (n x : Nat) (hn : 0 < n) :
    Num.sext n x =
      if x % 2 ^ (8 * n) < 2 ^ (8 * n - 1) then x % 2 ^ (8 * n)
      else x % 2 ^ (8 * n) + (2 ^ 64 - 2 ^ (8 * n)) := by
  have hpos : 0 < 2 ^ (8 * n - 1) := Nat.two_pow_pos _
  have h2 : 2 ^ (8 * n) = 2 * 2 ^ (8 * n - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hlt : x % 2 ^ (8 * n) < 2 * 2 ^ (8 * n - 1) := h2 ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
  simp only [Num.sext, Nat.pos_iff_ne_zero.mp hn, ite_false]
  split
  · rename_i h; simp [Nat.div_eq_of_lt h]
  · rename_i h
    have : x % 2 ^ (8 * n) / 2 ^ (8 * n - 1) = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    simp [this]

/-- For $n \ge 8$ and $x < 2^{64}$: $\mathcal{X}_n(x) = x$. -/
theorem sext_of_ge (n x : Nat) (hn : 8 ≤ n) (hx : x < 2 ^ 64) : Num.sext n x = x := by
  have hmod : x % 2 ^ (8 * n) = x :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
  have : 2 ^ 64 - 2 ^ (8 * n) = 0 :=
    Nat.sub_eq_zero_of_le (Nat.pow_le_pow_right (by decide) (by omega))
  simp [Num.sext, hmod, this]

/-! ## $\zeta$, the bitmask and skip (GP §A.2) -/

/-- $\zeta_j = \mathbf{c}_j$ for $j < |\mathbf{c}|$, and 0 past the end (GP eq. `instructions`). -/
theorem zeta_eq (P : Program) (j : Nat) :
    P.zeta j = if h : j < P.code.size then P.code[j].toNat else 0 := by
  unfold Program.zeta
  split
  · rename_i h; simp [h]
  · rename_i h; simp [h]

/-- $(\mathbf{k} \frown [1, 1, \dots])_j$ is $\mathbf{k}_j$ for $j < |\mathbf{k}|$, and 1 past the end. -/
theorem maskExt_eq (P : Program) (j : Nat) :
    P.maskExt j = if h : j < P.mask.size then P.mask[j] else true := by
  unfold Program.maskExt
  split <;> simp_all

/-- skip is the least $j < 24$ with $(\mathbf{k} \frown [1, 1, \dots])_{i+1+j} = 1$ … -/
theorem skip_eq_of (P : Program) (i j : Nat) (hj : j < 24)
    (hbefore : ∀ j' < j, P.maskExt (i + 1 + j') = false) (hat : P.maskExt (i + 1 + j) = true) :
    P.skip i = j := by
  unfold Program.skip
  suffices h : (List.range 24).find? (fun j => P.maskExt (i + 1 + j)) = some j by simp [h]
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨hat, j, by simpa using hj, by simp, fun k hk => ?_⟩
  simpa using hbefore k (by simpa using hk)

/-- … and 24 if there is none. -/
theorem skip_eq_24 (P : Program) (i : Nat) (h : ∀ j < 24, P.maskExt (i + 1 + j) = false) :
    P.skip i = 24 := by
  unfold Program.skip
  suffices h : (List.range 24).find? (fun j => P.maskExt (i + 1 + j)) = none by simp [h]
  simpa [List.find?_eq_none] using h

/-! ## Little-endian immediates (GP §A.5, operand definitions) -/

/-- $\mathcal{E}_0^{-1}(\zeta_{s \dots +0}) = 0$. -/
theorem zetaLE_zero (P : Program) (s : Nat) : P.zetaLE s 0 = 0 := rfl

/-- $\mathcal{E}_{n+1}^{-1}(\zeta_{s \dots+n+1}) = \zeta_s + 256 \cdot \mathcal{E}_n^{-1}(\zeta_{s+1 \dots+n})$. -/
theorem zetaLE_succ (P : Program) (s n : Nat) :
    P.zetaLE s (n + 1) = P.zeta s + 256 * P.zetaLE (s + 1) n := by
  simp only [Program.zetaLE, Program.zetaBytes, List.range_succ_eq_map, List.map_cons,
    List.map_map, Num.decodeLE]
  have hz : P.zeta s < 256 := by
    rw [zeta_eq]; split
    · exact UInt8.toNat_lt _
    · decide
  congr 2
  · simp [Nat.mod_eq_of_lt hz]
  · congr 1; apply List.map_congr_left; intro k _; simp [Function.comp, Nat.add_assoc, Nat.add_comm 1]

/-- A sign-extended immediate: $\mathcal{X}_n(\mathcal{E}_n^{-1}(\zeta_{s \dots+n}))$, reduced to 64 bits. -/
theorem immAt_eq (P : Program) (s n : Nat) :
    P.immAt s n = UInt64.ofNat (Num.sext n (P.zetaLE s n)) := rfl

/-! ## The opcode tables (GP §A.5)

The paper's instruction tables as lists of (opcode, name), and lemmas that jam-lean's lookups
read them, for every octet. -/

/-- The argument format of each opcode in $U$ (GP §A.5). -/
def formatTable : List (Nat × ArgFormat) :=
  [(0, .noArgs), (1, .noArgs), (2, .noArgs), (10, .oneImm), (20, .regExtImm), (30, .twoImm),
    (31, .twoImm), (32, .twoImm), (33, .twoImm), (40, .oneOffset), (50, .regImm), (51, .regImm),
    (52, .regImm), (53, .regImm), (54, .regImm), (55, .regImm), (56, .regImm), (57, .regImm),
    (58, .regImm), (59, .regImm), (60, .regImm), (61, .regImm), (62, .regImm), (70, .regTwoImm),
    (71, .regTwoImm), (72, .regTwoImm), (73, .regTwoImm), (80, .regImmOffset), (81, .regImmOffset), (82, .regImmOffset),
    (83, .regImmOffset), (84, .regImmOffset), (85, .regImmOffset), (86, .regImmOffset), (87, .regImmOffset), (88, .regImmOffset),
    (89, .regImmOffset), (90, .regImmOffset), (100, .twoReg), (101, .twoReg), (102, .twoReg), (103, .twoReg),
    (104, .twoReg), (105, .twoReg), (106, .twoReg), (107, .twoReg), (108, .twoReg), (109, .twoReg),
    (110, .twoReg), (120, .twoRegImm), (121, .twoRegImm), (122, .twoRegImm), (123, .twoRegImm), (124, .twoRegImm),
    (125, .twoRegImm), (126, .twoRegImm), (127, .twoRegImm), (128, .twoRegImm), (129, .twoRegImm), (130, .twoRegImm),
    (131, .twoRegImm), (132, .twoRegImm), (133, .twoRegImm), (134, .twoRegImm), (135, .twoRegImm), (136, .twoRegImm),
    (137, .twoRegImm), (138, .twoRegImm), (139, .twoRegImm), (140, .twoRegImm), (141, .twoRegImm), (142, .twoRegImm),
    (143, .twoRegImm), (144, .twoRegImm), (145, .twoRegImm), (146, .twoRegImm), (147, .twoRegImm), (148, .twoRegImm),
    (149, .twoRegImm), (150, .twoRegImm), (151, .twoRegImm), (152, .twoRegImm), (153, .twoRegImm), (154, .twoRegImm),
    (155, .twoRegImm), (156, .twoRegImm), (157, .twoRegImm), (158, .twoRegImm), (159, .twoRegImm), (160, .twoRegImm),
    (161, .twoRegImm), (170, .twoRegOffset), (171, .twoRegOffset), (172, .twoRegOffset), (173, .twoRegOffset), (174, .twoRegOffset),
    (175, .twoRegOffset), (180, .twoRegTwoImm), (190, .threeReg), (191, .threeReg), (192, .threeReg), (193, .threeReg),
    (194, .threeReg), (195, .threeReg), (196, .threeReg), (197, .threeReg), (198, .threeReg), (199, .threeReg),
    (200, .threeReg), (201, .threeReg), (202, .threeReg), (203, .threeReg), (204, .threeReg), (205, .threeReg),
    (206, .threeReg), (207, .threeReg), (208, .threeReg), (209, .threeReg), (210, .threeReg), (211, .threeReg),
    (212, .threeReg), (213, .threeReg), (214, .threeReg), (215, .threeReg), (216, .threeReg), (217, .threeReg),
    (218, .threeReg), (219, .threeReg), (220, .threeReg), (221, .threeReg), (222, .threeReg), (223, .threeReg),
    (224, .threeReg), (225, .threeReg), (226, .threeReg), (227, .threeReg), (228, .threeReg), (229, .threeReg),
    (230, .threeReg)]

/-- `formatOf?` reads `formatTable`. -/
theorem formatOf?_eq (n : Nat) (h : n < 256) :
    formatOf? n = (formatTable.find? (·.1 == n)).map (·.2) := by
  revert n; decide +kernel

/-- The opcodes of `NoArgsOp`. -/
def noArgsTable : List (Nat × NoArgsOp) :=
  [(0, .trap), (1, .fallthrough), (2, .unlikely)]

/-- `NoArgsOp.ofOpcode?` reads `noArgsTable`. -/
theorem NoArgsOp.ofOpcode?_eq (n : Nat) (h : n < 256) :
    NoArgsOp.ofOpcode? n = (noArgsTable.find? (·.1 == n)).map (·.2) := by
  revert n; decide +kernel

/-- The opcodes of `OneImmOp`. -/
def oneImmTable : List (Nat × OneImmOp) :=
  [(10, .ecalli)]

/-- `OneImmOp.ofOpcode?` reads `oneImmTable`. -/
theorem OneImmOp.ofOpcode?_eq (n : Nat) (h : n < 256) :
    OneImmOp.ofOpcode? n = (oneImmTable.find? (·.1 == n)).map (·.2) := by
  revert n; decide +kernel

/-- The opcodes of `RegExtImmOp`. -/
def regExtImmTable : List (Nat × RegExtImmOp) :=
  [(20, .loadImm64)]

/-- `RegExtImmOp.ofOpcode?` reads `regExtImmTable`. -/
theorem RegExtImmOp.ofOpcode?_eq (n : Nat) (h : n < 256) :
    RegExtImmOp.ofOpcode? n = (regExtImmTable.find? (·.1 == n)).map (·.2) := by
  revert n; decide +kernel

/-- The opcodes of `TwoImmOp`. -/
def twoImmTable : List (Nat × TwoImmOp) :=
  [(30, .storeImmU8), (31, .storeImmU16), (32, .storeImmU32), (33, .storeImmU64)]

/-- `TwoImmOp.ofOpcode?` reads `twoImmTable`. -/
theorem TwoImmOp.ofOpcode?_eq (n : Nat) (h : n < 256) :
    TwoImmOp.ofOpcode? n = (twoImmTable.find? (·.1 == n)).map (·.2) := by
  revert n; decide +kernel

/-- The opcodes of `OneOffsetOp`. -/
def oneOffsetTable : List (Nat × OneOffsetOp) :=
  [(40, .jump)]

/-- `OneOffsetOp.ofOpcode?` reads `oneOffsetTable`. -/
theorem OneOffsetOp.ofOpcode?_eq (n : Nat) (h : n < 256) :
    OneOffsetOp.ofOpcode? n = (oneOffsetTable.find? (·.1 == n)).map (·.2) := by
  revert n; decide +kernel

/-- The opcodes of `RegImmOp`. -/
def regImmTable : List (Nat × RegImmOp) :=
  [(50, .jumpInd), (51, .loadImm), (52, .loadU8), (53, .loadI8), (54, .loadU16), (55, .loadI16),
    (56, .loadU32), (57, .loadI32), (58, .loadU64), (59, .storeU8), (60, .storeU16), (61, .storeU32),
    (62, .storeU64)]

/-- `RegImmOp.ofOpcode?` reads `regImmTable`. -/
theorem RegImmOp.ofOpcode?_eq (n : Nat) (h : n < 256) :
    RegImmOp.ofOpcode? n = (regImmTable.find? (·.1 == n)).map (·.2) := by
  revert n; decide +kernel

/-- The opcodes of `RegTwoImmOp`. -/
def regTwoImmTable : List (Nat × RegTwoImmOp) :=
  [(70, .storeImmIndU8), (71, .storeImmIndU16), (72, .storeImmIndU32), (73, .storeImmIndU64)]

/-- `RegTwoImmOp.ofOpcode?` reads `regTwoImmTable`. -/
theorem RegTwoImmOp.ofOpcode?_eq (n : Nat) (h : n < 256) :
    RegTwoImmOp.ofOpcode? n = (regTwoImmTable.find? (·.1 == n)).map (·.2) := by
  revert n; decide +kernel

/-- The opcodes of `RegImmOffsetOp`. -/
def regImmOffsetTable : List (Nat × RegImmOffsetOp) :=
  [(80, .loadImmJump), (81, .branchEqImm), (82, .branchNeImm), (83, .branchLtUImm), (84, .branchLeUImm), (85, .branchGeUImm),
    (86, .branchGtUImm), (87, .branchLtSImm), (88, .branchLeSImm), (89, .branchGeSImm), (90, .branchGtSImm)]

/-- `RegImmOffsetOp.ofOpcode?` reads `regImmOffsetTable`. -/
theorem RegImmOffsetOp.ofOpcode?_eq (n : Nat) (h : n < 256) :
    RegImmOffsetOp.ofOpcode? n = (regImmOffsetTable.find? (·.1 == n)).map (·.2) := by
  revert n; decide +kernel

/-- The opcodes of `TwoRegOp`. -/
def twoRegTable : List (Nat × TwoRegOp) :=
  [(100, .moveReg), (101, .countSetBits64), (102, .countSetBits32), (103, .leadingZeroBits64), (104, .leadingZeroBits32), (105, .trailingZeroBits64),
    (106, .trailingZeroBits32), (107, .signExtend8), (108, .signExtend16), (109, .zeroExtend16), (110, .reverseBytes)]

/-- `TwoRegOp.ofOpcode?` reads `twoRegTable`. -/
theorem TwoRegOp.ofOpcode?_eq (n : Nat) (h : n < 256) :
    TwoRegOp.ofOpcode? n = (twoRegTable.find? (·.1 == n)).map (·.2) := by
  revert n; decide +kernel

/-- The opcodes of `TwoRegImmOp`. -/
def twoRegImmTable : List (Nat × TwoRegImmOp) :=
  [(120, .storeIndU8), (121, .storeIndU16), (122, .storeIndU32), (123, .storeIndU64), (124, .loadIndU8), (125, .loadIndI8),
    (126, .loadIndU16), (127, .loadIndI16), (128, .loadIndU32), (129, .loadIndI32), (130, .loadIndU64), (131, .addImm32),
    (132, .andImm), (133, .xorImm), (134, .orImm), (135, .mulImm32), (136, .setLtUImm), (137, .setLtSImm),
    (138, .shloLImm32), (139, .shloRImm32), (140, .sharRImm32), (141, .negAddImm32), (142, .setGtUImm), (143, .setGtSImm),
    (144, .shloLImmAlt32), (145, .shloRImmAlt32), (146, .sharRImmAlt32), (147, .cmovIzImm), (148, .cmovNzImm), (149, .addImm64),
    (150, .mulImm64), (151, .shloLImm64), (152, .shloRImm64), (153, .sharRImm64), (154, .negAddImm64), (155, .shloLImmAlt64),
    (156, .shloRImmAlt64), (157, .sharRImmAlt64), (158, .rotR64Imm), (159, .rotR64ImmAlt), (160, .rotR32Imm), (161, .rotR32ImmAlt)]

/-- `TwoRegImmOp.ofOpcode?` reads `twoRegImmTable`. -/
theorem TwoRegImmOp.ofOpcode?_eq (n : Nat) (h : n < 256) :
    TwoRegImmOp.ofOpcode? n = (twoRegImmTable.find? (·.1 == n)).map (·.2) := by
  revert n; decide +kernel

/-- The opcodes of `TwoRegOffsetOp`. -/
def twoRegOffsetTable : List (Nat × TwoRegOffsetOp) :=
  [(170, .branchEq), (171, .branchNe), (172, .branchLtU), (173, .branchLtS), (174, .branchGeU), (175, .branchGeS)]

/-- `TwoRegOffsetOp.ofOpcode?` reads `twoRegOffsetTable`. -/
theorem TwoRegOffsetOp.ofOpcode?_eq (n : Nat) (h : n < 256) :
    TwoRegOffsetOp.ofOpcode? n = (twoRegOffsetTable.find? (·.1 == n)).map (·.2) := by
  revert n; decide +kernel

/-- The opcodes of `TwoRegTwoImmOp`. -/
def twoRegTwoImmTable : List (Nat × TwoRegTwoImmOp) :=
  [(180, .loadImmJumpInd)]

/-- `TwoRegTwoImmOp.ofOpcode?` reads `twoRegTwoImmTable`. -/
theorem TwoRegTwoImmOp.ofOpcode?_eq (n : Nat) (h : n < 256) :
    TwoRegTwoImmOp.ofOpcode? n = (twoRegTwoImmTable.find? (·.1 == n)).map (·.2) := by
  revert n; decide +kernel

/-- The opcodes of `ThreeRegOp`. -/
def threeRegTable : List (Nat × ThreeRegOp) :=
  [(190, .add32), (191, .sub32), (192, .mul32), (193, .divU32), (194, .divS32), (195, .remU32),
    (196, .remS32), (197, .shloL32), (198, .shloR32), (199, .sharR32), (200, .add64), (201, .sub64),
    (202, .mul64), (203, .divU64), (204, .divS64), (205, .remU64), (206, .remS64), (207, .shloL64),
    (208, .shloR64), (209, .sharR64), (210, .and), (211, .xor), (212, .or), (213, .mulUpperSS),
    (214, .mulUpperUU), (215, .mulUpperSU), (216, .setLtU), (217, .setLtS), (218, .cmovIz), (219, .cmovNz),
    (220, .rotL64), (221, .rotL32), (222, .rotR64), (223, .rotR32), (224, .andInv), (225, .orInv),
    (226, .xnor), (227, .max), (228, .maxU), (229, .min), (230, .minU)]

/-- `ThreeRegOp.ofOpcode?` reads `threeRegTable`. -/
theorem ThreeRegOp.ofOpcode?_eq (n : Nat) (h : n < 256) :
    ThreeRegOp.ofOpcode? n = (threeRegTable.find? (·.1 == n)).map (·.2) := by
  revert n; decide +kernel

/-! ## Operands and decoding (GP §A.5) -/

/-- The register index $\min(12, n)$. -/
theorem regIdx_val (n : Nat) : (regIdx n).val = min 12 n := rfl

/-- $\mathcal{Z}_n(a)$: $a$ if $a < 2^{8n-1}$, otherwise $a - 2^{8n}$ (GP eq. `signedfunc`). -/
theorem signed_eq (n a : Nat) :
    Num.signed n a = if a < 2 ^ (8 * n - 1) then (a : Int) else (a : Int) - 2 ^ (8 * n) := rfl

/-- An offset: $\imath + \mathcal{Z}_n(\mathcal{E}_n^{-1}(\zeta_{s \dots+n}))$. -/
theorem offsetAt_eq (P : Program) (i s n : Nat) :
    P.offsetAt i s n = (i : Int) + Num.signed n (P.zetaLE s n) := rfl

/-- Decoding fails exactly when $\zeta_\imath \notin U$ … -/
theorem decode_none (P : Program) (i : Nat) (h : formatOf? (P.zeta i) = none) :
    P.decode i = none := by
  simp [Program.decode, h]

/-- … and otherwise follows the operand definitions of the opcode's subsubsection. Below,
    $\ell = \text{skip}(\imath)$, $r_{lo} = \min(12, \zeta_{\imath+1} \bmod 16)$, $r_{hi} = \min(12, \lfloor \zeta_{\imath+1} / 16 \rfloor)$.
    §A.5.1: -/
theorem decode_noArgs (P : Program) (i : Nat) (h : formatOf? (P.zeta i) = some .noArgs) :
    P.decode i = (NoArgsOp.ofOpcode? (P.zeta i)).map .noArgs := by
  simp [Program.decode, h]

/-- §A.5.2: $\nu_X = \mathcal{X}_{l_X}(\dots)$ with $l_X = \min(4, \ell)$. -/
theorem decode_oneImm (P : Program) (i : Nat) (h : formatOf? (P.zeta i) = some .oneImm) :
    P.decode i = (OneImmOp.ofOpcode? (P.zeta i)).map fun o =>
      .oneImm o (P.immAt (i + 1) (min 4 (P.skip i))) := by
  simp [Program.decode, h]

/-- §A.5.3: $r_A = r_{lo}$, $\nu_X = \mathcal{E}_8^{-1}(\zeta_{\imath+2 \dots+8})$. -/
theorem decode_regExtImm (P : Program) (i : Nat) (h : formatOf? (P.zeta i) = some .regExtImm) :
    P.decode i = (RegExtImmOp.ofOpcode? (P.zeta i)).map fun o =>
      .regExtImm o (regIdx (P.zeta (i + 1) % 16)) (UInt64.ofNat (P.zetaLE (i + 2) 8)) := by
  simp [Program.decode, h]

/-- §A.5.4: $l_X = \min(4, \zeta_{\imath+1} \bmod 8)$, $l_Y = \min(4, \max(0, \ell - l_X - 1))$. -/
theorem decode_twoImm (P : Program) (i : Nat) (h : formatOf? (P.zeta i) = some .twoImm) :
    P.decode i = (TwoImmOp.ofOpcode? (P.zeta i)).map fun o =>
      .twoImm o (P.immAt (i + 2) (min 4 (P.zeta (i + 1) % 8)))
        (P.immAt (i + 2 + min 4 (P.zeta (i + 1) % 8))
          (min 4 (P.skip i - min 4 (P.zeta (i + 1) % 8) - 1))) := by
  simp [Program.decode, h]

/-- §A.5.5: $\nu_X = \imath + \mathcal{Z}_{l_X}(\dots)$ with $l_X = \min(4, \ell)$. -/
theorem decode_oneOffset (P : Program) (i : Nat) (h : formatOf? (P.zeta i) = some .oneOffset) :
    P.decode i = (OneOffsetOp.ofOpcode? (P.zeta i)).map fun o =>
      .oneOffset o (P.offsetAt i (i + 1) (min 4 (P.skip i))) := by
  simp [Program.decode, h]

/-- §A.5.6: $r_A = r_{lo}$, $l_X = \min(4, \max(0, \ell - 1))$. -/
theorem decode_regImm (P : Program) (i : Nat) (h : formatOf? (P.zeta i) = some .regImm) :
    P.decode i = (RegImmOp.ofOpcode? (P.zeta i)).map fun o =>
      .regImm o (regIdx (P.zeta (i + 1) % 16)) (P.immAt (i + 2) (min 4 (P.skip i - 1))) := by
  simp [Program.decode, h]

/-- §A.5.7: $l_X = \min(4, \lfloor \zeta_{\imath+1} / 16 \rfloor \bmod 8)$, $l_Y = \min(4, \max(0, \ell - l_X - 1))$. -/
theorem decode_regTwoImm (P : Program) (i : Nat) (h : formatOf? (P.zeta i) = some .regTwoImm) :
    P.decode i = (RegTwoImmOp.ofOpcode? (P.zeta i)).map fun o =>
      .regTwoImm o (regIdx (P.zeta (i + 1) % 16)) (P.immAt (i + 2) (min 4 (P.zeta (i + 1) / 16 % 8)))
        (P.immAt (i + 2 + min 4 (P.zeta (i + 1) / 16 % 8))
          (min 4 (P.skip i - min 4 (P.zeta (i + 1) / 16 % 8) - 1))) := by
  simp [Program.decode, h]

/-- §A.5.8: as §A.5.7, with $\nu_Y$ an offset. -/
theorem decode_regImmOffset (P : Program) (i : Nat) (h : formatOf? (P.zeta i) = some .regImmOffset) :
    P.decode i = (RegImmOffsetOp.ofOpcode? (P.zeta i)).map fun o =>
      .regImmOffset o (regIdx (P.zeta (i + 1) % 16))
        (P.immAt (i + 2) (min 4 (P.zeta (i + 1) / 16 % 8)))
        (P.offsetAt i (i + 2 + min 4 (P.zeta (i + 1) / 16 % 8))
          (min 4 (P.skip i - min 4 (P.zeta (i + 1) / 16 % 8) - 1))) := by
  simp [Program.decode, h]

/-- §A.5.9: $r_D = r_{lo}$, $r_A = r_{hi}$. -/
theorem decode_twoReg (P : Program) (i : Nat) (h : formatOf? (P.zeta i) = some .twoReg) :
    P.decode i = (TwoRegOp.ofOpcode? (P.zeta i)).map fun o =>
      .twoReg o (regIdx (P.zeta (i + 1) % 16)) (regIdx (P.zeta (i + 1) / 16)) := by
  simp [Program.decode, h]

/-- §A.5.10: $r_A = r_{lo}$, $r_B = r_{hi}$, $l_X = \min(4, \max(0, \ell - 1))$. -/
theorem decode_twoRegImm (P : Program) (i : Nat) (h : formatOf? (P.zeta i) = some .twoRegImm) :
    P.decode i = (TwoRegImmOp.ofOpcode? (P.zeta i)).map fun o =>
      .twoRegImm o (regIdx (P.zeta (i + 1) % 16)) (regIdx (P.zeta (i + 1) / 16))
        (P.immAt (i + 2) (min 4 (P.skip i - 1))) := by
  simp [Program.decode, h]

/-- §A.5.11: as §A.5.10, with $\nu_X$ an offset. -/
theorem decode_twoRegOffset (P : Program) (i : Nat) (h : formatOf? (P.zeta i) = some .twoRegOffset) :
    P.decode i = (TwoRegOffsetOp.ofOpcode? (P.zeta i)).map fun o =>
      .twoRegOffset o (regIdx (P.zeta (i + 1) % 16)) (regIdx (P.zeta (i + 1) / 16))
        (P.offsetAt i (i + 2) (min 4 (P.skip i - 1))) := by
  simp [Program.decode, h]

/-- §A.5.12: $l_X = \min(4, \zeta_{\imath+2} \bmod 8)$, $l_Y = \min(4, \max(0, \ell - l_X - 2))$. -/
theorem decode_twoRegTwoImm (P : Program) (i : Nat) (h : formatOf? (P.zeta i) = some .twoRegTwoImm) :
    P.decode i = (TwoRegTwoImmOp.ofOpcode? (P.zeta i)).map fun o =>
      .twoRegTwoImm o (regIdx (P.zeta (i + 1) % 16)) (regIdx (P.zeta (i + 1) / 16))
        (P.immAt (i + 3) (min 4 (P.zeta (i + 2) % 8)))
        (P.immAt (i + 3 + min 4 (P.zeta (i + 2) % 8))
          (min 4 (P.skip i - min 4 (P.zeta (i + 2) % 8) - 2))) := by
  simp [Program.decode, h]

/-- §A.5.13: $r_A = r_{lo}$, $r_B = r_{hi}$, $r_D = \min(12, \zeta_{\imath+2} \bmod 16)$. -/
theorem decode_threeReg (P : Program) (i : Nat) (h : formatOf? (P.zeta i) = some .threeReg) :
    P.decode i = (ThreeRegOp.ofOpcode? (P.zeta i)).map fun o =>
      .threeReg o (regIdx (P.zeta (i + 1) % 16)) (regIdx (P.zeta (i + 1) / 16))
        (regIdx (P.zeta (i + 2) % 16)) := by
  simp [Program.decode, h]

end Spec.Pvm
