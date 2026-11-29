# M0 spike, ARM64: LNSym and sail-arm at Lean v4.36.0

Date: 2026-11-29. Scope: the ARM64 half of the M0 spike in
[recompiler-scoping.md](recompiler-scoping.md) §7. The RV64 half runs separately. Adam's criterion:
if an ARM64 model builds cleanly at Lean v4.36.0 and one PVM template (`add_64`) proves end to end
against it with kernel-checked tactics only, ARM64 becomes the first full target.

All builds ran in a 4-core, 15 GB container, in scratchpad clones. Nothing third-party is vendored
into this repository. The proof below is in [`lean/Spike/Arm64/`](../lean/Spike/Arm64), a standalone
lake project outside `lean/`'s build and AxiomCheck. It fetches LNSym and jam-lean at pinned commits.

## Result in one paragraph

**LNSym meets the criterion.**
- It builds unpatched at v4.36.0 in 1 m 22 s.
- The `add_64` template is proved against it through LNSym's own fetch, decode and execute, using
  only `propext`, `Classical.choice` and `Quot.sound`. That took 128 lines and about an hour, and
  the file elaborates in 2.4 s.

**sail-arm, Arm's authoritative model, is too heavy for routine use here.**
- Its 601k generated Lean lines built for 57 minutes.
- The decoder module was then killed by the kernel's out-of-memory killer at 13.4 GB, after every
  instruction-semantics module had built.

**LNSym's weakness is coverage.**
- It lacks divide, multiply-high, multiply-subtract, count-leading-zeros, bit-reverse and
  register-offset loads and stores, all of which the PVM templates need.
- Those would have to be added to LNSym and validated against sail-arm's emulator or real ARM64
  hardware.

**Recommendation:** ARM64-first is viable with LNSym as the proof model and sail-arm as the
validation oracle, provided we take on extending LNSym. The choice against a RISC-V pilot depends on
the RV64 spike's numbers.

## LNSym

| | |
|---|---|
| Source | [leanprover/LNSym](https://github.com/leanprover/LNSym) @ `9dbef107d4ffc5d1e9b0816c5b3f70d97c4de57e` (2026-11-28); source headers © Amazon |
| Licence | Apache-2.0 (`LICENSE`), the same as this repository |
| Upstream Lean | v4.35.0 |
| Build at v4.36.0 | **unpatched**: only `lean-toolchain` changed. `lake build Arm`: 128 jobs, 1 m 22 s. Building from git pins inside `lean/Spike/Arm64`, with jam-lean: 140 jobs, 55 s |
| Size | `Arm/` 14.3k lines in total, of which instruction semantics (`Arm/Insts/*/*.lean`) are 3.8k |
| Model shape | `ArmState` with GPRs, SIMD registers, PC, PSTATE, an error field, a byte memory, and a **separate program map**: `fetch_inst` reads from it, not from memory (a Harvard view). `stepi` = fetch, `decode_raw_inst`, `exec_inst`; `run n` iterates |
| Validation upstream | random co-simulation against AArch64 hardware (`Arm/Cosim.lean`). Not run here: this container is x86-64 |

**Coverage against what the PVM templates emit** (read from `Arm/Insts/**`):

| Need | LNSym |
|---|---|
| `ADD`/`SUB` (register, immediate), `AND`/`ORR`/`EOR`/`BIC`/`ORN` (shifted register) | yes |
| `LSLV`/`LSRV`/`ASRV`/`RORV` | yes (`Data_processing_two_source`) |
| `MADD` (`MUL` alias) | yes |
| `MSUB` (for rem), `SMULH`, `UMULH` (for mul_upper) | **"Unimplemented"** (`Data_processing_three_source.lean` lines 46–62) |
| `UDIV`, `SDIV` | **absent** |
| `CLZ`, `RBIT` (for leading/trailing zero bits) | **absent** (`RBIT`: "not modeled currently", `Data_processing_one_source.lean`) |
| `CSEL`/`CSINC`/`CSINV`/`CSNEG` | yes |
| `B`, `B.cond`, `CBZ`/`CBNZ`, `BR` (register) | yes |
| `MOVZ`/`MOVK`/`MOVN`, bitfield (`UBFM`/`SBFM`: zero- and sign-extension) | yes |
| `LDR`/`STR` unsigned immediate, unscaled, pair | yes |
| `LDR`/`STR` **register offset** (base + index) | **absent**. Workaround: `ADD` then an immediate-offset access, at an extra instruction per access |

**Axioms in what we touch.** `bv_decide` (and `native_decide`) appear inside LNSym's own lemmas:
`Arm/Insts/Common.lean` (16 `bv_decide`, 2 `native_decide`), `Arm/Memory/MemoryProofs.lean` and
`Arm/State.lean`. Our proof uses only the kernel-friendly ones (`r_of_w_same`, `r_of_w_different`,
`fst_AddWithCarry_eq_add`, definitions), and `#print axioms` confirms the result is clean. Memory
templates will need memory lemmas that avoid `MemoryProofs.lean`'s `bv_decide` uses, or reproved
versions of them.

## The `add_64` proof

File: [`lean/Spike/Arm64/Spike/Add64.lean`](../lean/Spike/Arm64/Spike/Add64.lean). Build:
`cd lean/Spike/Arm64 && lake build`; the file ends with `#print axioms`.

- `encAdd d n m`: our encoding of `ADD Xd, Xn, Xm` (shifted register, LSL #0, 64-bit).
- `decode_encAdd`: for **all** register fields, LNSym's `decode_raw_inst (encAdd d n m)` is
  `ADD (shifted register)` with those fields. Proof: 12 one-line bit-field lemmas through a
  `bvfield` macro (`getElem_extractLsb'`, `getLsbD_append`, a case split on the bit index,
  `omega`), then `simp +decide`.
- `regMap k = X k` (X0–X12): a fixed projection, `regMap_injective`, `regMap_ne_31`.
- `RegsRel s ω`: every PVM register `k` equals `X (regMap k)` as a `BitVec 64`.
- **`add64_step`**: if `s` is error-free, its fetched instruction is
  `encAdd (regMap d) (regMap a) (regMap b)`, and `RegsRel s ω` holds, then:
  - `RegsRel (stepi s) (P.exec i (.threeReg .add64 a b d) ω μ).regs`;
  - `read_pc (stepi s) = read_pc s + 4`, and `stepi s` is error-free;
  - on jam-lean's side: status `cont`, next pc `P.next i`, memory unchanged, no reads or writes.

```
'Spike.Arm64.add64_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Spike.Arm64.decode_encAdd' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Effort.** 128 lines including comments, about one hour, elaboration 2.4 s. Most of the time went
on finding the bit-vector lemma shapes for symbolic decoding (the `bvfield` macro). That carries over
to every instruction encoding. The jam-lean side was immediate, because `exec` on a three-register op
unfolds to `threeRegAlu`.

**Not proved here** (needed for real templates):
- a frame condition: GPRs outside X0–X12, flags, SIMD registers and memory are unchanged by
  `stepi`;
- that our Rust encoder produces `encAdd`;
- multi-instruction templates;
- anything about memory or control flow.

## sail-arm

| | |
|---|---|
| Source | [rems-project/sail-arm](https://github.com/rems-project/sail-arm) @ `329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8` (2026-11-26), `arm-v9.4-a` |
| Licence | BSD-3-Clause-Clear (`arm-v9.4-a/LICENSE`); derived from Arm's ASL. Apache-2.0-compatible, but grants no patent rights |
| Sail | [rems-project/sail](https://github.com/rems-project/sail) master `996bda46dbda6fdf1290fa2ffb01a3eac7536746`, built from source with opam (OCaml 5.2.1). It reports "0.20.3". Its Lean backend targets Lean v4.34.1 |
| Generate (`make gen_lean`) | **18 m 19 s** → 36 files, **601,272 lines**, 28 MB. Largest: `SysregsAutogen` 215k, `V8Base` 124k, `Instrs64Sve` 77k, `DecodeEnd` 54k, `Instrs64` 43k |
| Generated code | `noncomputable`, monadic (`SailM`, an `EStateM` over a register map and byte memory), `BitVec n`. No `axiom`, no live `sorry` (one is inside a commented-out block of `ArmExtras.lean`), no `partial def` |
| Build at v4.36.0 | lean-sail v10 builds unpatched. 84 of 91 targets built in **57 min**, almost serially (`V8Base` 1336 s, `SysregsAutogen` 1291 s, `Instrs64Sve` 442 s, `Instrs32` 183 s, `Instrs64Sme` 184 s, `Instrs64` 177 s) |
| Failure | **`DecodeEnd` killed by the out-of-memory killer** at 13.4 GB resident after 560 s (kernel log: "Memory cgroup out of memory: Killed process … (lean) … anon-rss:13708852kB"). `Fetch` and the top-level module never built |

**What this means.** A full sail-arm build needs a larger machine; I'd guess 32 GB or more, but that
is untested. It would cost about an hour of CPU in every clean CI build unless the oleans are cached.
The instruction semantics did build, so templates could be proved against `execute_*` functions
directly: for example `execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg`, with the decode
step stated separately. That function reads registers through `X_read`, writes PSTATE fields, and
draws `undefined_bitvector` values from the monad's choice source. A proof against it is feasible,
but clearly more work per instruction than against LNSym.

## x86-64 (static check only, no builds)

- **Sail x86 exists:** [rems-project/sail-x86-from-acl2](https://github.com/rems-project/sail-x86-from-acl2).
  It is a translator from ACL2's x86isa to Sail (Python, needing a live ACL2 with the x86isa books),
  plus a committed snapshot in `model/`: 65 files, about 32.9k lines of Sail.
  - Started 2020-06-22 as a student project by Patrick Taylor (supervised by Alasdair Armstrong
    and Peter Sewell), later extended by Thomas Bauereiss.
  - **Last commit 2024-11-29**, 169 commits in total: not maintained.
- **Coverage of our integer subset.**
  - Present:
    - arithmetic: `add`/`adc`/`sub`/`sbb`/`or`/`and`/`xor`/`cmp`/`test`, `mul`, `imul` (3 forms),
      `div`, `idiv`, `not`/`neg`;
    - shifts and rotates: `sal`/`sar`/`shl`/`shr`/`rcl`/`rcr`/`rol`/`ror`, `shld`/`shrd`;
    - moves and extension: `movzx`, `movsx`, `movsxd`, `cbw`/`cwde`/`cdqe`, `mov`, `lea`, with
      ModRM/SIB base+index addressing;
    - control and conditionals: `setcc`, `cmovcc`, `jcc` (one- and two-byte), near `jmp` direct and
      indirect, `call`, `ret`.
  - **Missing: `POPCNT`, `LZCNT`, `TZCNT`, and also `BSF`/`BSR`.** All dispatch to
    `x86_model_error("Opcode Unimplemented in x86isa!")` (`model/two_byte_opcodes_dispatch.sail`,
    opcodes 184, 188–189). The snapshot has 271 such stubs in the two-byte map alone. Whether
    current upstream x86isa has added these was not checked.
- **Licence:** translator BSD-2-Clause; `model/` BSD-3-Clause (Taylor, Capabilities Ltd) plus the
  ACL2 x86isa licence (`model/LICENSE`).
- **Lean:** `model/Makefile` has only a C emulator target, and nothing in the repo mentions Lean.
  Whether Sail's Lean backend accepts this model is **untested and unknown**. Regenerating it from
  current x86isa needs ACL2, SBCL and certified books.
- **Other models** (see [recompiler-scoping.md](recompiler-scoping.md) §1.5): ACL2 x86isa (162k
  lines, BSD-3, active, no Lean path), K x86-64 (broadest coverage, no Lean path), HOL4 L3 x64
  (11.5k lines), Isabelle AFP X86_Semantics (about 120 instructions). **No Lean x86 model exists.**
  - Cheapest credible route (my estimate): a hand-written Lean subset in LNSym's style, 50–80
    mnemonics, about 5–10k lines plus a proved REX/ModRM/SIB encoder and decoder, validated against
    hardware or K. Roughly 3–4 months.

## Recommendation

1. **The ARM64 criterion is met with LNSym.** ARM64-first is viable.
2. **The cost of ARM64-first is extending LNSym:** `MSUB`, `SMULH`, `UMULH`, `UDIV`, `SDIV`,
   `CLZ`, `RBIT`, and register-offset `LDR`/`STR`.
   - Each new instruction's semantics must be validated: differentially against sail-arm (its C
     emulator, or the Lean `execute_*` functions, which do build) and, where possible, on AArch64
     hardware with LNSym's co-simulation.
   - Contributing these upstream to LNSym (Apache-2.0) is preferable to a private fork, and either
     needs @parent's approval first.
   - Adding them is roughly two to three weeks of work, judging by the size of the existing
     instruction files. That is my estimate, not measured.
3. **sail-arm is the authority, not the everyday proof model.** It doesn't fully build in 15 GB,
   and proofs through its monad cost more per instruction. A later option is to prove LNSym's
   semantics of each instruction we emit equal to sail-arm's `execute_*` function. That would move
   LNSym from the trusted base to "proved against Arm's model", given a machine that can build it.
4. **Compare with the RV64 spike** before deciding: if the official RISC-V model is similarly light
   to prove against, the trade is authority (RISC-V Sail, official) against reaching the headline
   target sooner (ARM64 with an extended LNSym).

## Reproducing

```
cd lean/Spike/Arm64 && lake build        # fetches LNSym and jam-lean at pinned commits
```

sail-arm (scratchpad only, not part of this repo):
```
opam switch create sail ocaml-base-compiler.5.2.1; opam pin add sail <sail@996bda4>; opam install sail sail_lean_backend
cd sail-arm/arm-v9.4-a && make gen_lean
cd lean/armv9 && echo leanprover/lean4:v4.36.0 > lean-toolchain && lake update && lake build
```
