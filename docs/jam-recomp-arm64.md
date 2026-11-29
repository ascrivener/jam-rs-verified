# jam-recomp-arm64: the ARM64 encoder

Piece 3 of the proved PVM recompiler ([recompiler-core.md](recompiler-core.md)). The templates
emit `ArmInst` values. `encode` turns each one into the 32-bit instruction word, and the proofs
show that LNSym's decoder reads that word back as exactly the instruction the template wrote.

## The interface: `ArmInst`

`crates/jam-recomp-arm64/src/encode.rs`. Each variant is one mnemonic family, and each field is
one field of the instruction word.

| Variant | Mnemonics | LNSym class |
|---|---|---|
| `AddSubImm` | ADD/ADDS/SUB/SUBS (immediate), CMP/CMN | `DPI.Add_sub_imm` |
| `AddSubReg` | ADD/ADDS/SUB/SUBS (shifted register) | `DPR.Add_sub_shifted_reg` |
| `LogicalReg` | AND/ORR/EOR/ANDS, BIC/ORN/EON/BICS (shifted register), MOV (register) | `DPR.Logical_shifted_reg` |
| `LogicalImm` | AND/ORR/EOR/ANDS (bitmask immediate), TST | `DPI.Logical_imm` |
| `ShiftV` | LSLV/LSRV/ASRV/RORV | `DPR.Data_processing_two_source` |
| `Div` | UDIV/SDIV | `DPR.Data_processing_two_source` |
| `MulAdd` | MADD/MSUB, MUL | `DPR.Data_processing_three_source` |
| `MulHigh` | UMULH/SMULH | `DPR.Data_processing_three_source` |
| `Rbit`, `Clz`, `Rev` | RBIT, CLZ, REV16/REV32/REV | `DPR.Data_processing_one_source` |
| `CondSel` | CSEL/CSINC/CSINV/CSNEG, CSET | `DPR.Conditional_select` |
| `MovWide` | MOVN/MOVZ/MOVK | `DPI.Move_wide_imm` |
| `Bitfield` | SBFM/UBFM: LSL/LSR/ASR (immediate), SXTB/SXTH/SXTW, UXTB/UXTH | `DPI.Bitfield` |
| `LdStImm` | LDR/STR B/H/W/X, LDRSB/LDRSH/LDRSW (unsigned offset) | `LDST.Reg_unsigned_imm` |
| `Extr` | EXTR, ROR (immediate) | `DPI.Extract` |
| `LdStReg` | the same, register offset | `LDST.Reg_reg_offset` |
| `B` | B, BL | `BR.Uncond_branch_imm` |
| `BCond` | B.cond | `BR.Cond_branch_imm` |
| `Cbz` | CBZ/CBNZ | `BR.Compare_branch` |
| `BrReg` | BR, RET | `BR.Uncond_branch_reg` |
| `Nop` | NOP (HINT #0), padding | `BR.Hints` |
| `Adr` | ADR, ADRP | `DPI.PC_rel_addressing` |

- **Registers** are an enum, `Gpr` (`X0`–`X30`, `R31` = XZR or SP by instruction), so they need no
  bound.
- **Immediates** are newtypes holding the raw field (`Imm2`, `Imm6`, `Imm12`, `Imm19`, `Imm26`).
  They are built by checked constructors (`ImmN::new`) or by the offset helpers.

**Branch forms** (decision D7):
- `b_short`, `bcond_short` and `cbz_short` give the short form when the distance allows
  (±128 MiB, ±1 MiB, ±1 MiB).
- `jump_long` gives `ADRP X16 ; ADD X16, X16, #lo12 ; BR X16` (±4 GiB, position-independent).

## What is proved

**ISA-free part, in `lean/Refines/JamRecompArm64/Encode.lean`:**

| Theorem | Statement |
|---|---|
| `encode_spec` | for every `x` with `x.WF`, `encode x = ok w` with `w.bv = encWord x`. `encWord` is the spec word, a concatenation of the fields in the Arm ARM's layout |
| `Refines.JamRecompArm64.encode_ok` | `encode x` never fails, for every `x` (no `WF` needed: every shift amount is a constant) |
| `encode_le_spec` | `encode_le x` is the bytes `[w[7:0], w[15:8], w[23:16], w[31:24]]` |
| `Imm2_new_spec` … `Imm26_new_spec` | `ImmN::new v = Some i` exactly when `v < 2^N`, and then `i` holds `v` |
| `Imm2_lit_spec` … `Imm26_lit_spec`, `Imm*_zero_val` | literals: `ImmN::lit v` returns `v` when `v < 2^N` (a `const fn`, so an out-of-range literal in a `const` is a compile error), and `ImmN::ZERO` is 0 |
| `toWf`, `toWf_val` | a list of emitted instructions, each with its `WF` proof, as a `List WfInst` whose values are the original list |
| `imm26_offset_spec`, `imm19_offset_spec` | `Some` exactly when `to − from` (mod 2^64) is a multiple of 4 in range. The field is then well formed and satisfies `from + signExtend 64 (imm : 00) = to`, which is LNSym's branch target |
| `jump_long_spec` | `Some` exactly when the page distance fits 21 signed bits. It is then the three instructions above, with well-formed fields, and `(from >>> 12 <<< 12) + signExtend 64 (immhi : immlo : 0¹²) + lo12 = to` |
| `b_short_spec`, `bcond_short_spec`, `cbz_short_spec` | each short form is its variant with the offset helper's field |

**LNSym part, in `lean-isa/RecompArm64/`** (decision D6). The subset type is the subtype
`WfInst := {x : Inst // x.WF}`.

| Theorem | Statement |
|---|---|
| `Encode.decode_encWord` | for every `x : WfInst`, `decode_raw_inst (encWord x.1) = some (lnsymOf x)` |
| `Encode.encode_correct` | for every `x : WfInst`, `∃ w, encode x.1 = ok w ∧ decode_raw_inst w.bv = some (lnsymOf x)` |
| `Encode.lnsymOf_injective` | `Function.Injective lnsymOf` |
| `JumpLong.jump_long_steps` | if `jump_long from to = Some [i0, i1, i2]`, the state is error-free with `pc = from`, and the program holds `encWord i0/i1/i2` at `from`, `from+4`, `from+8`, then the first two steps are error-free at `pc = from+4` and `from+8`, and three `stepi`s give exactly `write_pc to (write_gpr 64 16 to s)`: only X16 and the PC change |

**The bridge `lnsymOf : WfInst → ArmInst`.**
- It goes constructor by constructor to LNSym's `ArmInst`, field to field.
- Registers, flags and enums map to constants.
- An `ImmN` maps to `BitVec.ofNatLT imm.val h`, with `h` from `WF`. Nothing is truncated or reduced.
- `ofNatLT_val` rewrites this to `imm.bv.setWidth N` for proofs.
- Fields the encoding fixes are constants: `S = 0` where there is no flag-setting form, `V = 0` on
  integer loads and stores, and `Ra = 31` on UMULH/SMULH.

**Hypotheses.** Only `x.WF` (every `ImmN` field below 2^N), carried by the subtype.
`Imm2_new_lt` … `Imm26_new_lt` and the offset helpers establish it. For constants, `WF` is
decidable.

All theorems pass `#print axioms` with only `propext`, `Classical.choice` and `Quot.sound`. They
use kernel-checked tactics only: no `bv_decide` and no `native_decide`. The decode proofs read the
fields with a simproc, `reduceExtractAppend`, built on `extractLsb'_append_eq_ite`, and finish
with `simp +decide`.

## What is not proved

- That LNSym's **execution** of these instructions is right. LNSym's semantics is in the trusted
  base (recompiler-core.md §4); the templates prove their behaviour over it. The one execution
  result here is `jump_long_steps`.
- **Register-offset loads and stores with UXTW, SXTW or SXTX.** These decode, but LNSym executes
  only `option = LSL`.
- **Semantic validity beyond decoding.** Some reserved encodings decode in LNSym, for example a
  32-bit shift amount ≥ 32 or a REV64 with `sf = W`. `WF` does not exclude them, and the templates
  must not emit them.
- That the 4 bytes are placed where LNSym's fetch reads them. That is the target's `CodeAt`
  (pieces 1 and 2a).

## Tests

- `llvm_mc_agrees`: an independent cross-check. LLVM's assembler (`llvm-mc -triple=aarch64`)
  assembles 112 cases and their bytes are compared with `encode_le`. The cases cover every family,
  every value of every enum field, and the ends of the immediate ranges.
- Rejection paths, each tested alone:
  - every checked constructor at its first out-of-range value;
  - each offset helper past each end of its range;
  - each offset helper on a misaligned target.
- `jump_long_reaches_target` checks the ADRP arithmetic across ±4 GiB.

## Building `lean-isa`

`lean-isa/` requires LNSym (the fork `ascrivener/LNSym`, pinned by commit) and then
`../lean`. The order matters: with `../lean` last, Mathlib's dependency pins (`Cli`) take
precedence over LNSym's doc tooling, and `lake exe cache get` works.

```
cd lean-isa && lake exe cache get && lake build && lake env lean AxiomCheck.lean
```

LNSym's `Arm/BitVec.lean` currently declares a global `BitVec.ext` (through
`attribute [local ext] BitVec`), which clashes with Aeneas's `BitVec.ext`. Until the fork drops
it, importing both fails.
