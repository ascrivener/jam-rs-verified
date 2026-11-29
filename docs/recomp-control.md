# Recompiler group 2c: control-flow templates

Status: **statements approved by @parent (2026-11-29); C-a…C-g approved as recommended**; `controlTemplateOK` proved for every control row (kernel-only). Written 2026-11-29.

Inputs: [recompiler-core.md](recompiler-core.md) (§2.4, §2.6, §2.7, §8), [jam-pvm.md](jam-pvm.md),
`lean/Recomp/Core/*` (with #74), 2a's `lean-isa/RecompArm64/{Target,Step,Insts}.lean`, the encoder's
`jump_long` (#73), 2b's exit contract (docs/recomp-mem.md D-d). No other JAM or PVM implementation
was read.

Lean: `lean-isa/RecompArm64/Templates/Control.lean` (type-checked statements, no proofs).

## 1. Rows and their jam-lean meaning

From `Spec.Pvm.exec_*` and `Spec.Pvm.{sjump,branch,djump}_eq`:

| Row | jam-lean | Terminator |
|---|---|---|
| `trap` | ☇ | yes |
| `fallthrough` | `sjump i (next i)` | yes |
| `unlikely` | ▸ at `next i` (no check) | no |
| `ecalli x` | ħ x, φ, μ unchanged | no |
| `jump x` | `sjump i x` | yes |
| `load_imm_jump a x y` | φ_a := x, then `sjump i y` (☇ keeps the write) | yes |
| `branch_op_imm a x y` | `branch i y (φ_a op x)` | yes |
| `branch_op a b x` | `branch i x (φ_a op φ_b)` | yes |
| `jump_ind a y` | `djump i ((φ_a + y) mod 2^32)` | yes |
| `load_imm_jump_ind a b x y` | address from the **old** φ_b; φ_a := x; then `djump` (∎ and ☇ keep the write) | yes |

`branch` panics whenever b ∉ ϖ or next i ∉ ϖ, **whether or not the condition holds**. So a branch
that resolves to ☇ must panic on both arms, not only the taken one.

## 2. Templates (`emitControl`)

Branch forms by decision D7, `near` ⇔ code ≤ 1 MiB. Near: `B`, `B.cond`. Far (approved C-e):
`ADR X16, #0 ; movConst X17, (t − here) ; ADD X16, X16, X17 ; BR X16`, any distance, bytes
independent of the code base; `B.!cond +32` over it. Every length
depends only on the row and `near`.

| Row | Code |
|---|---|
| `trap` | `jumpTo panic` |
| `fallthrough`, `jump` | `jumpTo target` |
| `unlikely` | one scratch `MOVZ X13, #0`, then the next template |
| `load_imm_jump` | `movConst Xa, x ; jumpTo target` (target is the panic stub when `sjump` panics) |
| `branch_op_imm` | `movConst X14, x ; CMP Xa, X14 ; B.cond target ; B else` |
| `branch_op` | `CMP Xa, Xb ; B.cond target ; B else` |
| `ecalli x` | `movConst X14, x ; MOVZ X13, #5 ; movConst X15, ı ; jumpTo exit` |
| `jump_ind`, `load_imm_jump_ind` | below |

`else` is `contAddr` (= `entryC (next i)`), or the panic stub when `target` is the panic stub. The
conditions are EQ, NE, LO, LS, HS, HI, LT, LE, GE, GT (signed rows compare as signed 64-bit; this
matches `regImmBranchCond_eq`, `twoRegBranchCond_eq`).

**djump** (base register r, offset y; `pre` is `movConst Xa, x` for `load_imm_jump_ind`, else empty):

```
  MOVZ/MOVK X14, y[31:0] ; ADD W13, Wr, W14     ; X13 = a = (φ_r + y) mod 2^32   (old φ_r)
  pre                                            ; φ_a := x, before the jump decides
  MOVZ X14, #0xFFFF, LSL 16 ; CMP X13, X14 ; B.EQ halt
  ORR X14, XZR, X13, LSR #1 ; ADD X15, X14, X14 ; CMP X13, X15 ; B.NE panic     ; a odd
  SUB X14, X14, #1                               ; k = a/2 − 1 (2^64 − 1 if a = 0)
  movConst X15, |𝐣| ; CMP X14, X15 ; B.HS panic  ; a = 0 or a > 2|𝐣|
  ORR X14, XZR, X14, LSL #3 ; LDR X16, [X22, X14] ; BR X16
halt:  MOVZ X13, #1 ; MOVZ X14, #0 ; MOVZ X15, #0 ; jumpTo exit
panic: jumpTo panic
```

The table entry is `entryC 𝐣_k` when 𝐣_k ∈ ϖ, else the panic stub (`LayoutSpec`, in memory by
`Fixed`), which is jam-lean's last two `djump` cases. The table itself is emitted by the compiler
(`Module.djump`, relocated by `place`); this group only reads it.

Only scratch X13–X15 and X16 are written besides φ_a. No template stores to memory; only the stubs
write the context block.

## 3. Exits: two stub contracts (`PanicOK`, `ExitOK`)

The same shape as 2b asked for (docs/recomp-mem.md D-d), so 2d implements one panic stub and one
exit stub for both groups:

- **`PanicOK L p`**: from *any* state at `p` with `Fixed`, `RegsRel φ`, `MemRel μ`, X19 = ϱ (not only
  as an index's entry), reach `AtExit ⟨☇, 0, ϱ, ⊥, φ, μ⟩` within a `Segment`.
- **`ExitOK L e`**: from `e` with `Fixed`, `RegsRel r.regs`, `MemRel r.mem`, X19 = r.gas, X13/X14 =
  `statusWords r.status`, X15 = r.pc, reach `AtExit r` within a `Segment`. ϱ̃ is **derived** by
  the stub: ⊤ exactly for F and ħ (`exitCharged`), which is every exit of §2.7. This frees a
  register: the far form clobbers X16, so X16 cannot carry an argument.

My uses: halt (kind 1, ı 0, ⊥), host (kind 5, payload x, ı = i, ⊤).

## 4. The obligation (`ControlTemplateOK B exitStub`)

Frozen `TemplateOK` restricted to `IsControl`, at assembly level exactly as 2a's `TemplateOKAsmOn`
(code as decoded instructions; `templateOKOn_of_asm` gives the byte level), with three added
hypotheses: `ControlCtxOK` (§5), `PanicOK L (B.panicStub L)` and `ExitOK L (exitStub L)`. The
conclusion is the core's `InstrPost`, unchanged.

**What it does not prove**: anything about the stubs themselves (2d); that the djump table in
memory is the right one (the compiler's `LayoutSpec` and the loader); timing.

## 5. Discrepancies and requests (all approved 2026-11-29; applied by the compiler child's interface PR)

The frozen `TemplateOK` does not give the control templates enough to be provable. Each item below
is a fact about the compiler's layout, collected in `ControlCtxOK`.

- **C-a. Static targets must be code addresses, 4-aligned.** `B`/`B.cond` need `target − here` to be
  a word offset within range. `TemplateOK` gives `CodeHas` only for the template itself and the
  stubs, and nothing about `c.target`, `c.contAddr` (for terminators) or alignment. Needed:
  `InCode` of `entryL i`, `target`, `contAddr` (terminators), the panic stub and the exit stub.
- **C-b. "Resolved ☇" must be recognisable.** A ☇-resolving branch must panic on both arms (§1), so
  the template compares `target` with the panic stub. That is sound only if a continuing target is
  never the panic stub: `r.1 = .cont → c.target ≠ panicStub`. The compiler has it (stubs come first,
  entries after). Alternative: a `targetPanics : Bool` field in `Ctx`/`EmitCtx`.
- **C-c. `fallthrough` needs its resolution.** `staticResolve` omits it, so for `fallthrough` with
  next i ∉ ϖ the template cannot know it must panic (`contAddr = entryC (next i)` is only the panic
  stub through `LayoutSpec`). Proposed: `staticResolve (.noArgs .fallthrough) = some (sjump i (next i))`,
  and the Rust `resolve` the same.
- **C-d. djump needs the table and its length.** `TemplateOK` has no fact relating `L.djumpTable` to
  `P.jumpTable` (`LayoutSpec` has it, but the template does not receive it), and the Rust `EmitCtx`
  has no `|𝐣|`. Proposed: `DjumpTableFor L panicStub P` as a hypothesis (or a `CtxFor` conjunct), and
  `EmitCtx.djump_len: u64` (compiler fills it from `prog.jump_table.len()`).
- **C-e. Long branches have a range.** `jump_long` is ±4 GiB and `None` beyond. A 2^25-byte program
  with large templates can exceed 4 GiB of code. Options: (1) the compiler proves code < 2^32 − 2^12
  bytes from a maximum template size (may be false; to check); (2) the far form becomes
  `ADR X16, #0 ; movConst X17, (t − here) ; ADD X16, X16, X17 ; BR X16` (7 instructions, any
  distance). Recommended: (2) if (1) fails. `ControlCtxOK` currently carries the bound.
- **C-f. Relocation and ADRP.** The Rust emits with code offsets; the Lean `Ctx` holds absolute
  addresses. `jump_long`'s ADRP field depends on the 4 KiB page of `from` and `to`, so the bytes agree
  only if `codeBase` is 4 KiB aligned. `place` should require it (or (2) above removes the issue).
- **C-g. The dispatcher sends `trap`, `fallthrough`, `unlikely` and `ecalli` to `misc` (2d).**
  `templates/mod.rs::group` puts `NoArgs` and `OneImm` in group 3. Since 2c owns these rows: route them
  to `control` (a `mod.rs` change, compiler child's file), or I write them into `misc.rs`.
- **C-h. 2b's alignment.** 2b's `callCode` uses `bField (t − here)` to the slow path; it needs the same
  alignment fact as C-a.

## 6. What is proved

| Claim | Theorem |
|---|---|
| Every control row's template implements jam-lean's gas-free step (`InstrPost`), for every context the compiler can produce, given the approved layout facts and the two stub contracts | `Recomp.Arm64.Control.controlTemplateOK` |
| The djump sequence reaches jam-lean's `djump` (halt, every panic case, the table entry) | `Recomp.Arm64.Control.djTail_ok` |
| A control row ends a block exactly as `ctrlTerm` says; control rows touch no memory | `Spec.Recomp.isTerminator_of_ctrl`, `Spec.Recomp.isMemRow_ctrl` |
| The branch conditions are 64-bit `==`/unsigned/signed comparisons | `Spec.Recomp.regImmBranchCond_bv`, `Spec.Recomp.twoRegBranchCond_bv` |
| `branch` from its taken-case resolution | `Spec.Recomp.branch_of_cont`, `Spec.Recomp.branch_of_panic` |
| `B`/`B.cond` land exactly between 4-aligned code addresses of a ≤ 1 MiB code; the far form reaches any address | `bField_ok`, `condField_ok`, `jumpTo_run` |
| The ten conditions after `CMP` | `cond_of_cmp` |

**Not yet proved**: that the Rust `control.rs` (via Aeneas) emits exactly `emitControl` (the
`hemit` premise of `templateOKOn_of_asm`); that the stubs meet `PanicOK`/`ExitOK` (2d).

## 7. Handoff (2026-11-29, for after compaction)

**Branch:** `claude/recomp-control-v2` (the PR comes from here; `claude/recomp-control` is stale and stays
as it is). Head 0df06ef.

**Where things stand**
- `Recomp.Arm64.Control.controlTemplateOK` (lean-isa/RecompArm64/Templates/ControlOK.lean) is proved for
  every control row, against #76's `TemplateOK`. AxiomCheck (lean-isa) passes: 609 theorems, std axioms only.
  Files: `Stubs.lean` (PanicOK/ExitOK/exitCharged), `Templates/Control{,Steps,Run,Rows,Djump,OK}.lean`,
  `lean/Spec/Recomp/Control.lean`.
- Rust `crates/jam-recomp-arm64/src/templates/control.rs` and `control/tests.rs` (11 tests) are done. It uses
  the encoder's `jump_far`, and rows outside the group get one NOP. `lean/Generated` is regenerated with the
  pinned Aeneas (tools/bin holds it locally; `scripts/extract.sh`).
- `lean/Refines/JamRecompArm64/Templates.lean`, `section control`: `control_len_ok`, `control_emit_len`,
  `control_len_mono`, `control_len_pos` are proved (`ControlLen.len_spec`, `emit_spec`; about 50 s each).
- At handoff time a full `lean/` + `lean-isa/` build and AxiomCheck had been started but its result had not
  been read yet. Rerun them.

**Open items, in order**
1. Rebase onto main: #77 (2a) merged as e08ed34, and #80 merged as 736cbb1.
   - Drop the TEMP commit bbbe6d8, which patched 2a's Target.lean.
   - #80: `Fixed` gains `gpr exitReg = L.exitAddr` (exitReg = X24). Update `inv_frame`/`inv_set` (ControlRun),
     which use 2a's `fixed_frame`. Check that 2a's version now covers X24. Templates never write X24, and
     `Kept` must include X24.
   - #80 also changes `Called` and `ChargeTemplateOK`; neither is used by 2c.
   - 2a's final Step.lean has no `bImm`/`bField`/`exec_bImm`; 2c defines them in Control.lean/ControlSteps.lean.
     If 2a's merged version reintroduces them, deduplicate.
2. Rerun the full builds and AxiomCheck (lean and lean-isa) and the crate tests, then open the PR from -v2
   with the template's Claims section. Merge with the compiler child's `claude/recomp-compile-spec-v2`: both
   touch Templates.lean's control section, and mine (real proofs) is the one to keep.
3. Switch Stubs.lean to the shared file once 2d (session_01FAPLseMRTQZhGfGebAv2R8, claude/recomp-misc)
   publishes it. The contract is identical; 2b agreed to it.
4. The byte-level link (`hemit` for `templateOKOn_of_asm`): the Aeneas `control.emit`, encoded, equals
   `emitControl` under `lnsymOf`, with `Ctx` absolute addresses mapped to `EmitCtx` offsets. This includes
   bridging `jump_far_steps` (approved to do here).
5. README what's-proved row and preconditions (PanicOK, ExitOK, ControlCtxOK) in the PR.

**Decisions** (all @parent, 2026-11-29)
- The statements are approved.
- C-a…C-g are approved as recommended and applied in #76/#78.
- The exit contract derives ϱ̃ from the status.
- The far form is jump_far everywhere.
- The PR comes from -v2.
- The jump_far_steps bridge is deferred to the hemit step.

**Next step:** item 1.
