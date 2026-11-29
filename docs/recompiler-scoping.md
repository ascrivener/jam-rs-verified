# A proven PVM recompiler: scoping report

Status: research and planning only. Nothing here is implemented or proved. Written 2026-11-29.

The goal (Adam): a recompiler from PVM programs to native code. The emitted machine code is proved,
against a formal ISA model in Lean, to behave exactly like jam-lean's PVM (`PVM/` in
[ascrivener/jam-lean](https://github.com/ascrivener/jam-lean): $\Psi_1$, $\Psi$, gas, memory, exit statuses).
Plan: a RISC-V (RV64) pilot first, then ARM64 as the headline target, with x86-64 later.

Sources are linked inline. Every jam-lean reference is to the commit this repository pins,
`224d892090f64a14f425bc58638a0eb3844e960d`. Facts I could not confirm are marked **unconfirmed**. No JAM
or PVM implementation other than jam-lean was read: not PolkaVM, not JAR, and no other team's
recompiler.

---

## Summary and recommendation

**Recommendation in one line.** Build a simple template recompiler, written in Rust and proved via
Aeneas as a **verified compiler** (correct for every program). The proof is split into a
target-neutral block-simulation theorem plus per-ISA lemmas. Do the RV64 pilot against the
**official Sail RISC-V model translated to Lean**, and ARM64 against **LNSym or sail-arm**, chosen by
a spike in month 1.

The key points:

1. **The ISA models exist and are usable.**
   - *RV64.* Sail's Lean backend is real and actively developed, though labelled experimental. The
     official RISC-V model translates to about 174k lines of Lean that build, and the translation
     has been built on our exact Lean version (v4.36.0) by another project. Licence: BSD-2.
   - *ARM64, two options.* LNSym is an Apache-2.0 hand-written Armv8 subset in Lean 4, co-simulated
     against hardware, on Lean v4.35.0 and active. sail-arm is the Armv9.4 model generated from Arm's
     ASL (BSD-3-Clear, 466k lines of Sail). It has a Lean target, but no published Lean build, and its
     Coq and Isabelle versions are notoriously large.
   - *x86-64.* No Lean model exists. ACL2 x86isa, the K semantics and the HOL4 L3 model are the
     references to port from.
2. **jam-lean's PVM is well suited to compilation.**
   - Gas is charged once per basic block, on entry, and the block cost depends only on the code. The
     emitted code needs one compare-and-subtract per block against a constant, computed at compile
     time by the same proved Rust function the interpreter will use.
   - Static jumps are checked at compile time.
   - jam-lean already proves that gas can be abstracted away (`psi_freeRun`), which splits the
     proof neatly.
3. **Prior art says this is feasible, and shows what to copy.**
   - From Jitterbug: one stepwise theorem plus a lemma per instruction.
   - From CakeML: a target-neutral core plus a per-ISA encoder lemma. CakeML's ISA-specific proofs
     for 5 ISAs were about 4.9k lines.
   - From CakeML's FFI: host calls as exits to designated addresses.
   - The lesson from CompCert and Jitterbug: their real bugs sat in the *trusted* parts (the
     assembler, the printer, the offset table). So we emit bytes from a proved encoder, keep the jump
     tables inside the proof, and trust only the ISA model, the loader, the OS and the CPU.
   - **No prior work proves exact gas metering in emitted native code.** That part is new.
4. **Memory sandboxing: explicit checks first.**
   - Emit an inline page-permission check before each load and store, with a slow path that
     reproduces jam-lean's exact fault and panic rules.
   - Guard pages and signal handlers would bring the MMU and the OS's signal delivery into the
     claim. Guard pages also cannot represent 4 KiB PVM pages on hosts with 16 KiB pages, such as
     Apple silicon.
   - Guard pages can come later as a flagged trusted assumption, if performance demands it.
5. **Verified compiler, not translation validation, for the core.** A template compiler without
   cross-block optimisation is the easy case for a once-and-for-all proof. Checking each compiled
   program instead would mean running a checker inside the Lean kernel per program (impractical at
   up to 32 MiB of code), or proving a checker anyway. Translation validation fits later
   optimisations, as a proved Rust validator.
6. **Trusting the recompiler itself (§5).** I compared three options:
   - Rust proved via Aeneas;
   - a recompiler written and proved in Lean;
   - an unproved recompiler plus a proved per-program checker.

   Rust via Aeneas stays the recommendation: it adds nothing to the trusted base README already
   states. The Lean option would cut proof effort but adds Lean's compiler and runtime to the
   trusted base and changes the project from Rust components to Lean ones, which is Adam's call.
   The checker option pays off only for optimisations. The runtime glue is covered there too:
   entry and exit stubs proved like templates, the host loop proved against `psiHFuel` with the
   native call as a stated hypothesis, and the loader trusted.

**One finding that changes the plan: proof automation.** Lean's `bv_decide` bit-blaster, which LNSym
and similar projects lean on heavily, records its result as a generated native-code axiom. Since
Lean v4.29.0 `#print axioms` shows axioms such as `…._native.bv_decide.ax_1_5`
([Lean API docs](https://lean-lang.org/doc/api/Lean/Elab/Tactic/BVDecide.html),
[v4.29.0 release notes](https://lean-lang.org/doc/reference/latest/releases/v4.29.0),
[Zulip announcement](https://leanprover-community.github.io/archive/stream/270676-lean4/topic/Heads.20up.3A.20changes.20to.20native_decide.20(and.20bv_decide).html)).
Our rule allows only `propext`, `Classical.choice` and `Quot.sound`, so every bit-vector proof about
machine code must use kernel-checked tactics (`bv_omega`, `simp`, `decide +kernel`, hand proofs).
This is the biggest single effort multiplier.
**Decided (Adam, 2026-11-29):** the three-axiom rule stays. Emitted-code proofs use
kernel-checked tactics only, and the M0 spike measures the cost per instruction under this rule.

**First concrete step.** A two-week spike:
- build the Sail RV64 Lean model, restricted to RV64IM plus Zba/Zbb, at v4.36.0, next to `lean/`;
- prove one PVM template (`add_64` → `add`) end to end against it, with kernel-only tactics;
- report build time, the axiom check and the proof effort per instruction;
- in parallel, try LNSym and sail-arm's Lean output at v4.36.0.

**Estimate, very rough.**
- RV64 pilot, full $\Psi$ simulation for all 139 opcodes with explicit bounds checks: about **4–6
  months** of the current multi-session setup.
- ARM64 after that: about **2–3 months**, reusing the target-neutral proof.
- Risks that could double this: Sail-Lean maturity and version drift, and the cost of kernel-only
  bit-vector proofs.

---

## 1. ISA models usable from Lean

### 1.1 Sail's Lean backend

- **It exists.** It lives in
  [rems-project/sail](https://github.com/rems-project/sail) at `src/sail_lean_backend/`. The first
  commit was 2024-09-24, and there are about 265 commits since, the latest on 2026-11-26.
- **First release: Sail 0.19 (2025-03-11).** Its CHANGELOG reads: "Lean backend (HIGHLY
  EXPERIMENTAL) … will likely not compile all Sail programs"
  ([CHANGELOG](https://github.com/rems-project/sail/blob/sail2/CHANGELOG.md),
  [ocaml.org copy](https://ocaml.org/p/sail/0.20/CHANGELOG.html)). The latest release is 0.20.3
  (2026-09-23), with "fixes for Sail to Lean/Rocq".
- **Runtime library.** It is [rems-project/lean-sail](https://github.com/rems-project/lean-sail),
  split out 2025-12-11, with tags v5–v9.
  - Generated code is a shallow embedding into
    `EStateM (Sail.Error ue) (SequentialState …)`, with an `ExceptT` layer for early return.
  - Registers are an `Std.ExtDHashMap` from register to value.
  - **Memory is a byte map `Nat → BitVec 8` with no protection model.**
  - Bit-vectors are Lean core `BitVec n` (lean-sail `Sail/ConcurrencyInterfaceV1.lean`).
- **Maturity signals.**
  - Short-circuit `&&` and `||` with effects were fixed only on 2026-10-19, after 0.20.3.
  - Output of 0.20.3 broke on Lean 4.34 because `assert` became Lean syntax
    ([sail#1765](https://github.com/rems-project/sail/issues/1765), closed 2026-10-15).
  - Loops become do-notation `while` or fuel-bounded `whileFuelM`.
  - A `--lean-partial-function` flag emits `partial def`.
  - **Unconfirmed:** whether the do-notation loops in the model's top-level step are opaque
    (`partial`) to proofs. The pilot must check this, because it decides whether we reason about
    the model's `step` or only about its `execute` on decoded instructions.
- **People.**
  - Cambridge (Grosser, Stefanesco), Galois and LindyLabs
    ([sail-riscv-lean README](https://github.com/opencompl/sail-riscv-lean)).
  - Talk: L. Stefanesco, "Bringing ISA semantics to Lean and Lean-MLIR", March 2025
    ([slides](https://docs.google.com/presentation/d/1MurxuCHCqZOaEUP4WuE42q-OmxTLxCffLubcWS96v0k/htmlpresent)).
  - The Lean-MLIR team uses the Lean RISC-V semantics to verify LLVM's RISC-V instruction selection
    ([LLVM Dev Meeting 2026-04 slides](https://www.llvm.org/devmtg/2026-04/slides/technical_talk/technical_talk_cicolini_kuhn.pdf)).
  - Lean FRO or AWS involvement: not found.

### 1.2 Sail RISC-V in Lean

- **The official model is Sail.** [riscv/sail-riscv](https://github.com/riscv/sail-riscv) is
  "adopted by RISC-V International". Spike is still described as the de-facto golden reference,
  with Sail the candidate successor
  ([RISC-V Summit Europe 2026](https://ics.jku.at/files/2026RISC-V_Summit_Europe_RVVTS_SailRV_Spike.pdf)).
  Licence: **BSD-2-Clause**
  ([LICENCE](https://github.com/riscv/sail-riscv/blob/master/LICENCE)).
- **A Lean translation exists and builds.**
  [opencompl/sail-riscv-lean](https://github.com/opencompl/sail-riscv-lean) is regenerated daily
  (2025-02-15 to 2026-08-20). It has 160 files and about 174k lines (`InstsEnd.lean` alone is 72k).
  - Its committed build log ends "Build completed successfully (135 jobs)", at roughly 300 s of
    module time.
  - It is pinned at **Lean v4.29.0** and lean-sail v5.
  - It has no `sorry`. **It has 75 `axiom`s, all in the hand-written `RiscvExtras.lean`**, covering
    floating point, LR/SC reservations, randomness and similar. Our AxiomCheck would flag any
    theorem that touches them. Integer-only templates should not.
  - That repository has no LICENSE file. The upstream model is BSD-2. We should generate our own
    copy rather than vendor theirs.
  - Upstream sail-riscv can build the Lean directly (`--target generated_lean_rv64d`, CI workflow
    `compile-lean.yml`).
- **Our Lean version.** Verified-zkEVM built the Sail RISC-V Lean model on **Lean v4.36.0** with
  lean-sail v8, applying a recorded Sail patch and adapting a few proofs
  ([riscv-zkvm PR #19](https://github.com/Verified-zkEVM/riscv-zkvm/pull/19), merged 2026-11-20).
  Sail master targets v4.34.1. Plan to build from a pinned Sail commit plus a pinned lean-sail, and
  bump them together with Aeneas, as our pin rule already says for toolchain bumps.
- **Restricting it to our subset.**
  1. Build-time module selection: `-DSAIL_MODULES="…"`
     ([lean_emulator README](https://github.com/riscv/sail-riscv/blob/master/lean_emulator/README.md)).
     This drops whole extensions (F, D, V, C, …) from the generated Lean, though the base (RV64I) is
     always present.
  2. The JSON config's `supported` flags
     ([config.json.in](https://github.com/riscv/sail-riscv/blob/master/config/config.json.in)).
     These are runtime flags, so the code stays in the output.
  3. Our own restriction in the theorem: we prove one lemma per instruction we emit, and the
     invariant that the code region contains only those encodings.

  How small a module set still type-checks is **unconfirmed**.
- **Precedent for proofs on it.**
  [ship-your-interpreter](https://github.com/ldct/ship-your-interpreter) proves a WHILE-language
  semantics against a RISC-V binary using the vendored Lean model, with axioms limited to
  `propext`, `Classical.choice` and `Quot.sound`. That is the same discipline as ours.
- **Caveat.** The instruction decoder (`encdec_*`) is `noncomputable` in the proof build, so a
  separate executable variant exists for emulation
  ([sail-riscv lean_emulator](https://github.com/riscv/sail-riscv/tree/master/lean_emulator)).
  That is fine for proofs, but `decide`-style kernel evaluation of decoding will not work. Plan
  decode lemmas per instruction form instead.

### 1.3 Sail ARM64 (sail-arm)

- **What it is.** [rems-project/sail-arm](https://github.com/rems-project/sail-arm) has v8.5-a,
  v9.3-a and v9.4-a.
  - v9.4-a was translated automatically by Arm's ASL-to-Sail tool from Arm's 2023-03 ASL. It
    covers AArch32, AArch64, SVE and SME, plus hand-written glue.
  - Size: about **466k lines** of Sail, 160k of them system-register definitions.
  - Licence: **BSD-3-Clause-Clear**, which grants no patent rights. The ASL source itself is under
    Arm's proprietary ASL licence
    ([Arm ASL licence](https://documentation-service.arm.com/static/6901ca9402789941c1920b3a)).
- **The Lean target exists** (`make gen_lean`, added 2025-04-05, commits through 2026-11-26), but no
  generated Lean snapshot is published. **Unconfirmed: whether the v9.4 Lean output type-checks,
  and its size and build time.**
- **The other provers' versions are huge.**
  - The Coq snapshot is 843k lines (42 MB). The Isabelle snapshot is 1.34M lines and needs up to
    32 GB of heap (snapshot READMEs in the repo).
  - Islaris reports that in Coq "even simple definition unfoldings take an unreasonably long time or
    fail to terminate". One `ldrb` spans more than 2,000 lines of model
    ([Islaris, PLDI 2022](https://pub.ista.ac.at/~msammler/paper/islaris.pdf)).
  - Islaris's answer was Isla: symbolically execute the full model under constraints (EL, SP, …) to
    get a small trace per opcode, and verify those traces
    ([Isla, CAV 2021](https://www.cl.cam.ac.uk/~pes20/isla/isla-cav2021.pdf)). An Isla-to-Lean
    experiment exists ([isla-lean](https://github.com/philzook58/isla-lean)), not inspected.

### 1.4 Alternatives

- **LNSym** ([leanprover/LNSym](https://github.com/leanprover/LNSym)) is a hand-written Armv8
  AArch64 subset in Lean 4, with a symbolic simulator.
  - Licence Apache-2.0; Lean v4.35.0; active (last commit 2026-11-28); originally from Amazon (source
    headers).
  - Coverage: about 40 instruction-class files (integer data processing, branches, loads and stores,
    some SIMD, AES and SHA). The ISA model is about 14k lines; the tactics about 7k.
  - Validation: random co-simulation against real AArch64 hardware (`Arm/Cosim.lean`).
  - Its proofs use `bv_decide`, `bv_check` and `native_decide`, which we cannot use (see the
    summary). Its *model* is still usable with kernel-only proofs.
  - Whether it covers every ARM64 instruction we would emit (for example `CLZ`, `RBIT`, `UMULH`,
    `SMULH`, `SDIV`, `UDIV`) is **unconfirmed** and is the first thing the ARM64 spike checks.
- **Arm's machine-readable spec directly.** Arm publishes the MRS as JSON
  ([Arm blog](https://developer.arm.com/community/arm-community-blogs/b/architectures-and-processors-blog/posts/working-with-mrs-data)).
  The open BSD package holds only a subset
  ([mirror](https://kernel.googlesource.com/pub/scm/linux/kernel/git/maz/AARCHMRS/+/HEAD)); the full
  ASL is proprietary. Tools exist:
  [ASLi](https://github.com/alastairreid/asl-interpreter),
  [Intel's fork](https://github.com/IntelLabs/asl-interpreter),
  [ASLp](https://github.com/UQ-PAC/aslp) (partial evaluation to simple code) and
  [Galois asl-translator](https://github.com/GaloisInc/asl-translator). No ASL-to-Lean tool exists.
  Building one would redo what ASL-to-Sail plus Sail-to-Lean already do, so this is not
  recommended.
- **A hand-written subset model for RV64.** This is feasible (LNSym shows the pattern), but every
  validated Lean RISC-V model I found is derived from Sail: sp1-lean
  ([reservoir](https://reservoir.lean-lang.org/@succinctlabs/sp1-lean)), Jolt's Lean work
  ([ePrint 2026/2157](https://eprint.iacr.org/2026/2157)) and Lean-MLIR. The one hand-written model
  found, evm.asm, says its semantics "are vibe-generated and have NOT been validated"
  ([reservoir](https://reservoir.lean-lang.org/@Verified-zkEVM/EvmAsm)). If we ever need a small
  model for proof speed, the right construction is a hand-written subset **proved equal to Sail per
  instruction** (Isla-style summaries), not a replacement for it. The RISC-V architecture tests
  ([riscv-arch-test / ACT4](https://github.com/riscv-non-isa/riscv-arch-test/blob/main/doc/README.adoc))
  use Sail for expected results and give a ready differential corpus.
- **Other references.** [riscv-coq](https://github.com/mit-plv/riscv-coq) is in Coq, RV32/64IMA,
  used by bedrock2. The HOL4 L3 RISC-V model (22k lines) is in
  [HOL `examples/l3-machine-code/riscv`](https://github.com/HOL-Theorem-Prover/HOL).

### 1.5 x86-64, for later

| Model | Coverage | Notes |
|---|---|---|
| [ACL2 x86isa](https://github.com/acl2/acl2/tree/master/books/projects/x86isa) | IA-32e 64-bit mode and more | 162k lines of Lisp, BSD-3, active; used for machine-code proofs and at Centaur ([Goel et al.](https://arxiv.org/pdf/1912.10285)) |
| [Sail x86 (from ACL2)](https://github.com/rems-project/sail-x86-from-acl2) | a "core user-mode fragment" | 35k lines of Sail; no commits since 2024-11; whether Sail's Lean backend handles it is unconfirmed |
| [K x86-64](https://fsl.cs.illinois.edu/publications/dasgupta-park-kasampalis-adve-rosu-2019-pldi.pdf) (PLDI 2019) | 3155 user-level Haswell instruction variants | strongest coverage; K, not a prover |
| HOL4 L3 x64 ([HOL repo](https://github.com/HOL-Theorem-Prover/HOL)) | the subset CakeML uses | 11.5k generated lines |
| [Isabelle AFP X86_Semantics](https://www.isa-afp.org/entries/X86_Semantics.html) | about 120 instructions | over-approximating |
| Lean | none found | |

**Porting estimate** (my inference, not a sourced figure). A recompiler subset of x86-64 is roughly
50–80 mnemonics. It needs about 5–10k lines of Lean semantics, plus the hard part: a proved
REX/ModRM/SIB encoder. Add a tactic layer comparable to LNSym's 7k lines, and validation by
co-simulation against hardware or the K/x86isa models. Allow 3–4 months after ARM64. x86-64 also
has only 16 general-purpose registers: 13 PVM registers plus the memory base, gas and scratch do not
fit, so spilling is needed, which is a further reason to do it last.

### 1.6 Lean version compatibility

| Component | Lean pinned |
|---|---|
| our `lean/` (Aeneas toolchain) | v4.36.0 |
| Sail master backend | v4.34.1 (2026-11-09) |
| Sail 0.20.3 release, lean-sail v5–v9, opencompl/sail-riscv-lean | v4.29.0 |
| LNSym | v4.35.0 |
| Verified-zkEVM riscv-zkvm (Sail RISC-V model) | **v4.36.0** (PR #19) |

The ISA model must build on the same toolchain as `lean/`, because a single theorem relates Aeneas
output, jam-lean and the ISA model. Sail tracked Lean in about 16 bumps from 2024-10 to 2026-11, with
a 7-month gap at v4.29. Expect to carry small patches, and pin the Sail commit, the lean-sail commit
and the generated output together in `tools/aeneas-pin` (or a sibling pin file). Commit the generated
model like `lean/Generated`, regenerated in CI.

---

## 2. Prior art

| System | Architecture | Effort / size | Trusted | Lesson for us |
|---|---|---|---|---|
| **CompCert** ([Leroy, JAR 2009](https://arxiv.org/abs/0902.2137)) | verified compiler in Coq; forward simulations flipped to backward by determinism; target is an abstract `Asm` with pseudo-instructions | 2009 backend about 37k lines of Coq, about 2 person-years (§8) | Asm semantics, pseudo-instruction expansion, printer, assembler and linker ([Monniaux & Boulmé, ESOP 2022](https://arxiv.org/abs/2201.10280)) | real bugs sat in the trusted tail (printer, macro expansion, clobber specs). **Prove against bytes from a proved encoder.** AbsInt's [Valex](https://www.absint.com/factsheets/factsheet_valex_arm_web.pdf) checks binaries after the fact |
| **CakeML backends** ([Fox et al., CPP 2017](https://www.cl.cam.ac.uk/~mom22/cpp17.pdf)) | verified compiler in HOL4; target-neutral proofs down to a small `ASM`; each ISA supplies `encode` plus a lemma that the L3 model's `next` over the bytes implements one ASM step; FFI = jumps to designated `ffi_entry_pcs` plus an oracle | per-ISA proofs for 5 ISAs: **1,091 lines of config plus 3,813 lines of proof** | L3 ISA models, HOL4, loader (`code_installed` hypothesis) | **our template for adding ARM64 after RV64**, and for host calls. The L3 Armv8 model was later validated against Arm's ASL ([Kanabar et al., ITP 2021](https://drops.dagstuhl.de/opus/volltexte/2021/13896/pdf/LIPIcs-ITP-2021-1.pdf)) |
| **Jitk** ([OSDI 2014](https://css.csail.mit.edu/jitk)) | BPF → CompCert Cminor, then CompCert | n/a | CompCert's trusted base | reusing a verified backend is cheap but inherits its trust |
| **Serval** ([SOSP 2019](https://www.cs.columbia.edu/~rgu/publications/sosp19-nelson.pdf)) | ISA interpreters in Rosette, symbolic evaluation to SMT | n/a | Rosette, SMT | push-button per-instruction checks |
| **Jitterbug** ([OSDI 2020](https://www.usenix.org/system/files/osdi20-nelson.pdf)) | verified eBPF JITs; **a stepwise metatheorem proved in Lean (1,492 lines)** reduces correctness to prologue, per-instruction and epilogue lemmas, checked by SMT | interpreters: RISC-V 1,571 lines, Arm64 1,166; specs 160–340 lines per JIT; found 16 new bugs in deployed JITs | offset table and code layout well-formedness, interpreters, SMT; excludes memory permissions and the icache | **the shape of our proof.** Its only missed historical bugs were in the offset table it trusted: **our jump tables must be inside the proof** |
| **vWasm** ([Bosamiya et al., USENIX Security 2022](https://www.usenix.org/system/files/sec22-bosamiya.pdf)) | F* compiler to x86-64, proving **sandbox safety only**, not correctness; masking or compare-and-branch bounds | about 2 person-years; x64 semantics 2,068 lines | F*, Z3, x64 model, printer, assembler | small-step semantics and an early unstructured CFG simplified the proofs; most proofs are architecture-independent |
| **VeriWasm** ([NDSS 2021](https://github.com/PLSysSec/veriwasm)) | post-hoc validation of Lucet x86 output (isolation, not correctness) | n/a | the validator | a validator for an uncustomised compiler is hard to make sound (CVE-2021-32629, cited by Bosamiya et al.) |
| **Crocus** ([ASPLOS 2024](https://cs.wellesley.edu/~avh/veri-isle-preprint.pdf)) | SMT checking of Cranelift aarch64 lowering rules | n/a | SMT, rule semantics | rediscovered a 9.9-severity sandbox-escape CVE: lowering rules are where sandboxes break |
| **seL4 binary verification** ([Sewell, Myreen, Klein, PLDI 2013](https://www.cl.cam.ac.uk/~mom22/pldi13.pdf)) | translation validation: gcc output decompiled into HOL4 against the ARM L3 model, then matched to C by SMT; extended to RV64 ([TS project](https://trustworthy.systems/projects/TS/compiler-correctness)) | -O1 fully, -O2 mostly; decompilation 6–8 h | ISA model, graph-refine and SMT, ELF import, loader | translation validation copes with optimising, untrusted emitters; loops were the hard part. A per-block template compiler is the easy case |
| **Myreen's verified JIT** ([POPL 2010](https://www.cl.cam.ac.uk/~mom22/jit/jit.pdf)) | HOL4, x86 with self-modifying code and an icache model | n/a | x86 model | a JIT's code installation can be modelled, but at a cost. We keep code installation in the trusted loader |
| **Islaris** ([PLDI 2022](https://pub.ista.ac.at/~msammler/paper/islaris.pdf)) | Isla symbolically executes full Sail models into per-opcode traces, verified in Iris/Coq | n/a | Isla, SMT (a prototype re-checks traces against Sail's Coq output) | **summarise each opcode once against the full model, then reason with the summaries** |
| **Verified eBPF interpreters and JITs** ([CertrBPF, CAV 2022](https://link.springer.com/chapter/10.1007/978-3-031-13188-2_15)) | Coq interpreter refined to C; a later hybrid rBPF JIT that compiles only ALU code to ARM (details unconfirmed: the Springer page is behind a login redirect) | n/a | CompCert C, printer | hybrid "JIT the easy instructions, interpret the rest" is a valid stepping stone |

**Gas and metering.** I found **no verified compiler or JIT that proves exact gas or instruction
counting in emitted native code.** The nearest relatives:
- CerCo's labelling approach, which carries exact block costs from 8051 object code back to source
  ([CerCo](https://rd.springer.com/content/pdf/10.1007%2F978-3-319-12466-7_1.pdf));
- verified stack bounds through CompCert
  ([Carbonneaux et al., PLDI 2014](https://www.cs.yale.edu/homes/hoffmann/papers/veristack2014.pdf));
- CakeML's clock, which allows the machine to stop early with "resource limit hit"
  ([Owens et al., ESOP 2016](https://www.cl.cam.ac.uk/~mom22/esop16.pdf)). That is not exact.

We need exact equality: gas is part of the state relation and of the result.

**Sandboxing in verified systems.** Every verified system found uses explicit inline checks (vWasm)
or has no sandbox at all (CompCert, CakeML). Jitterbug explicitly leaves page permissions unmodelled.

---

## 3. A proof-oriented recompiler design

### 3.1 What jam-lean's PVM requires (read for a compiler writer)

| Fact (jam-lean `PVM/`) | Where | Consequence |
|---|---|---|
| 139 valid opcodes in 13 argument formats | `Tables.lean` `validOpcodes`, `Instr.lean` | 139 templates, many sharing a shape |
| 13 registers of 64 bits | `Exec.lean`, `Invocation.lean` `initialRegs` | fit in registers on RV64 and ARM64 (31 GPRs each) |
| **Gas is charged once per basic block, on entry.** `chargeGas` subtracts $\varrho^\Delta(\mathfrak{L}(\imath))$ when the charged flag $\tilde\varrho$ is clear, then sets it. A terminator whose step continues clears it again | `Machine.lean` `Program.chargeGas`, `Program.step` | one compare-and-subtract per block |
| **The block cost is not a sum of per-instruction costs.** $\varrho^\Delta$ is the cycle count of a simulated out-of-order pipeline (reorder buffer of 32, 4 decode slots, 5 starts per cycle, units (4,4,4,1,1)), giving $\max(x_c - 3, 1)$. It depends only on the code, the mask and the block start | `Gas.lean` `Sim.*`, `Program.blockCost` | computed **at compile time** by the Rust gas function (`crates/jam-pvm/src/gas.rs`, planned, to be proved equal to `blockCost`). The emitted code holds only constants |
| Out of gas changes nothing: $\infty$, $\imath$ = the instruction where the charge failed, registers and memory as before | `Machine.lean` `runFuel` | the check precedes any effect of the block |
| A memory error is decided **per instruction, before its effect**. It is the least inaccessible index among the bytes read and written, mod $2^{32}$: below $2^{16}$ it is ☇ (panic), otherwise $\Finv$ at that index's page base | `Memory.lean` `memoryException`, `Machine.lean` `finalState` | every load and store needs a check that reports *exactly* that address, including accesses that wrap past $2^{32}$ |
| Pages are 4 KiB, each $\emptyset$, R or W, anywhere in $2^{32}$ | `Memory.lean` | a permission byte per page (1 MiB table) represents this exactly |
| Static jumps panic unless the target is in $\varpi$; branches also require the fall-through to be in $\varpi$ | `Exec.lean` `sjump`, `branch` | decided at compile time: emit a direct jump or an unconditional panic |
| `djump(a)`: $a = 2^{32}-2^{16}$ halts; $a = 0$, odd, or above $2\lvert\mathbf{j}\rvert$ panics; else jump to $\mathbf{j}_{a/2-1}$ if it is a block start, else panic | `Exec.lean` `Program.djump` | a native table indexed by $a/2-1$, entries pre-resolved to code addresses or a panic stub |
| `ecalli` (opcode 10) is **not** a terminator. $\Psi$ exits with $\hbar \times h$, $\imath$ = the `ecalli`, state unchanged. $\Psi_H$ resumes at $\imath + 1 + \text{skip}(\imath)$ **with the charged flag kept**, so the rest of the block is not charged again | `Tables.lean` `terminatorOpcodes`, `Invocation.lean` `psiHFuel` | each `ecalli` needs a resume entry point that skips the gas check |
| $\Psi$ may be entered at any $\imath$ with any $\tilde\varrho$; an invalid blob, or an $\imath$ that is not a valid instruction start, panics | `Blob.lean` `deblob`, `Machine.lean` `runFuel` | an entry table indexed by $\imath$; invalid blobs compile to a panic-only module |
| Halt and panic return $\imath = 0$ and clear $\tilde\varrho$ | `Machine.lean` `runFuel` | exit stubs set these fields |
| **Gas abstraction:** every $\Psi$ run not ending in $\infty$ is a gas-free run with the same exit, registers and memory | `Logic/Free.lean` `psi_freeRun` | the proof splits into a gas-free simulation plus a gas lemma |
| A proved-equal fast $\Psi$ with per-index tables (`psi_eq_psiFast`); an experimental symbolic executor with a soundness theorem | `Fast/Basic.lean`, `SymExec/Sound.lean` | the "prepared program" view the compiler needs is already modelled |

### 3.2 Shape of the recompiler

- **Written in Rust in the provable style**, translated by Aeneas, like the interpreter crates.
- Input: the blob $\mathfrak{p}$. Output: a `NativeModule`, made of:
  - the code bytes (from a proved encoder, not an assembler);
  - an **entry table** indexed by PVM $\imath$, holding two native addresses per instruction start:
    entry *with* charge and entry *without*;
  - the **djump table**;
  - constants: block costs, and the memory and permission-table offsets.
- **No cross-instruction optimisation in the pilot.** Each PVM instruction starts at its own native
  label, and every block begins with its gas check. This keeps the simulation lock-step at
  instruction granularity (Jitterbug style). Optimisations come later, behind translation
  validation (§4).

### 3.3 Per-instruction templates

- Each opcode maps to a fixed sequence of native instructions, parameterised by registers and
  immediates.
- One lemma per template against the ISA model: from a native state related to $(\imath, \varphi, \mu)$,
  running the template reaches the next label (or an exit stub) in a state related to
  `freeStep`'s result.
- Templates reuse the existing ALU proofs: the 29 `Refines.JamPvmAlu.<op>_spec` theorems already
  pin the Rust ALU to jam-lean. The native template is proved against the same jam-lean function
  (`PVM.Exec.threeRegAlu`).
- **RV64 matches the PVM closely.** PVM 32-bit ops sign-extend their result (`sext 4 (...)`,
  `Exec.lean`), as RV64's `*W` instructions do. PVM division by zero gives $2^{64}-1$ and remainder
  by zero gives the dividend; signed overflow gives the dividend and remainder 0 (`Exec.lean`
  `divU64`, `divS64`, `remS64`). As far as I know this is RISC-V M's behaviour. **To confirm** against
  the Sail model in the pilot; the source is the M-extension chapter of the
  [RISC-V unprivileged spec](https://docs.riscv.org/reference/isa/unpriv/m-st-ext.html), which I did
  not fetch.
- **Bit counting.** `clz`, `ctz`, `cpop`, rotates and `sext.b/h` need **Zbb** (ratified 2021,
  [RISC-V bitmanip](https://docs.riscv.org/reference/isa/unpriv/b-st-ext.html)). Without Zbb they
  are short loops, which is worse for proofs.
- **ARM64 needs more glue.**
  - 32-bit ops zero-extend, so a `sxtw` follows. Division by zero needs an explicit check (`UDIV` by
    zero returns 0, from the Arm ARM; **unconfirmed** here).
  - General-purpose `CNT` and `CTZ` exist only with FEAT_CSSC (optional from Armv8.7, per a
    [secondary source](https://www.corsix.org/content/arm-cssc); compiler support in
    [LLVM](https://reviews.llvm.org/D138488)). So emit `RBIT`+`CLZ` for ctz and a SWAR sequence for
    popcount. That keeps SIMD registers out of the model.

### 3.4 Register mapping

- **RV64.** 31 usable GPRs ($x_0$ is zero). Map the 13 PVM registers to fixed callee-saved and
  temporary registers. Reserve:
  - the memory base $B$ (PVM address $a$ lives at native $B + a$);
  - the permission-table base $T$;
  - the gas counter;
  - the djump-table base;
  - 2–3 scratch registers.

  That uses about 20 of 31.
- **ARM64.** 31 GPRs. Avoid `x18` (the platform register on Apple), and keep `x29`/`x30` for the
  frame and link on the ABI boundary.
- The mapping is a fixed function, so the state relation reads each PVM register from one native
  register. A projection, no computation: the same discipline as our bridges.

### 3.5 Gas

- **At each block start**, emit:
  `if gas <u cost then exit(OOG, ı) else gas -= cost`,
  where `cost = blockCost P ı` is computed by the compiler.
- The **entry table** gives two addresses per instruction start:
  - *charge*: for entering with $\tilde\varrho = \bot$. It charges $\varrho^\Delta(\mathfrak{L}(\imath))$, the cost of the
    block containing $\imath$, as `chargeGas` does, then jumps to $\imath$'s label;
  - *no charge*: for $\tilde\varrho = \top$, which is the case on resume after `ecalli`.
- The native code tracks $\tilde\varrho$ implicitly: it is $\top$ everywhere inside a block after its
  check. The exit stubs write it out as jam-lean's `runFuel` does (cleared on halt and panic, kept on
  fault and host).
- **Proof.** Gas is a native register related by equality to $\varrho$. Using `psi_freeRun`, the
  gas-free simulation is proved once. A separate lemma shows that the block check is taken exactly
  when `chargeGas` returns $\infty$, and that the subtraction equals jam-lean's. The only link to the
  pipeline simulation is the compile-time constant, through the Rust `blockCost` theorem.

### 3.6 Jumps and djump

- **Static targets** (`jump`, branches, `load_imm_jump`, `fallthrough`): the compiler checks
  $b \in \varpi$ (and the fall-through, for branches) and emits a direct native jump, or a jump to
  the panic stub.
- **djump.**
  1. Compute $a = (\varphi_A + x) \bmod 2^{32}$ (masking the native 64-bit sum).
  2. Compare with $2^{32}-2^{16}$ and jump to the halt stub.
  3. Check $a \ne 0$, $a$ even, and $a/2 \le \lvert\mathbf{j}\rvert$.
  4. Load the native address from the table at $a/2 - 1$. The compiler pre-resolves entries that
     are not block starts to the panic stub.
- **Proof.** The table is data in the native memory, related entrywise to $\mathbf{j}$ and $\varpi$. This
  is where Jitterbug's trusted offset table was wrong, so it is inside our theorem.

### 3.7 Memory sandboxing and exit statuses

- **Explicit checks first** (recommended).
  - Native layout: a 4 GiB region at $B$ holding PVM memory byte for byte, and a 1 MiB permission
    table at $T$, one byte per 4 KiB page (0 = $\emptyset$, 1 = R, 2 = W).
  - Fast path for an access of $n \le 8$ bytes at $a$: if the access stays in one page and doesn't
    wrap, load `perm[a >> 12]`, compare (R for loads, W for stores) and do the access at $B + a$.
  - Everything else goes to a **slow path**: page-crossing, wrapping, or a failed check. It
    computes jam-lean's `memoryException` exactly: the least inaccessible index mod $2^{32}$, then
    panic below $2^{16}$, else fault at the page base.
  - The slow path is a shared subroutine, proved once.
- **Exits.** Every exit (halt, panic, fault, host, OOG) jumps to a stub that stores the status, the
  value $\imath$, $\tilde\varrho$ and the registers to a context block, then returns to the caller.
  The theorem's conclusion is "the ISA model reaches the exit address in a state related to
  $\Psi$'s result".
- **Guard pages and signals: later, as a flagged trusted assumption.**
  - On a fault, the hardware would trap and an OS signal handler would map the native PC back to
    $\imath$.
  - That puts address translation, the page tables, the signal delivery and the handler in the
    trusted base. Sail RISC-V's Lean memory has no protection model (§1.1), and Islaris does not
    model address translation either.
  - Guard pages also cannot express 4 KiB PVM permissions where host pages are 16 KiB (Apple
    silicon, per a WWDC note quoted in
    [Ruby bug #17850](https://bugs.ruby-lang.org/issues/17850)) or 64 KiB.
  - They also do not reproduce jam-lean's "least inaccessible index" or the $2^{32}$ wrap without a
    slow path anyway.
  - So they are an optimisation for later, needing Adam's agreement to a new trusted assumption.

### 3.8 Host calls

- `ecalli h` compiles to "store $\imath$ and $h$, exit with $\hbar$". The registers are already in
  the context block.
- **The native module implements $\Psi$, not $\Psi_H$.** The host loop $\Psi_H^{\ast}$ (call the
  handler, resume at $\imath + 1 + \text{skip}(\imath)$ with $\tilde\varrho$ kept) is Rust in the node,
  proved via Aeneas separately against `psiHFuel`. It re-enters through the entry table's
  *no-charge* address.
- This is CakeML's FFI pattern ([CPP 2017](https://www.cl.cam.ac.uk/~mom22/cpp17.pdf)) with a
  simpler oracle: the handler is jam-lean's parametric `HostFn`.

### 3.9 The simulation theorem (sketch)

Lean-ish notation. `compile` is the Aeneas translation of the Rust recompiler, `RV` the Sail RV64
model, and `psi` jam-lean's $\Psi$.

```lean
/-- The native state `s` holds module `m` (code, entry and djump tables, permission table) at its
    fixed addresses, and the code region is disjoint from everything the code writes.
    Established by the trusted loader. -/
def Loaded (m : NativeModule) (s : RV.State) : Prop := …

/-- `s` represents PVM state (ı, ϱ, ϱ̃, φ, μ): PVM register k is in native register `regMap k`;
    gas is in `gasReg`; for every a < 2^32, the byte at B + a is μ.read a; perm[a / 2^12] encodes
    μ's access to page a / 2^12; the PC is m's entry address for (ı, ϱ̃). -/
def AtEntry (m : NativeModule) (s : RV.State) (i : Nat) (gas : UInt64) (ch : Bool)
    (ω : Regs) (μ : Memory) : Prop := …

/-- `s` is at m's exit address, and its context block reads back as `r` (status, ı, ϱ, ϱ̃, φ, μ). -/
def AtExit (m : NativeModule) (s : RV.State) (r : PVM.Result) : Prop := …

theorem compile_correct (p : ByteArray) (m : NativeModule) (hc : compile p = .ok m)
    (i : Nat) (gas : UInt64) (ch : Bool) (ω : Regs) (μ : Memory) (s : RV.State)
    (hL : Loaded m s) (hE : AtEntry m s i gas ch ω μ) :
    ∃ n, AtExit m (RV.run n s) (psi p i gas ch ω μ) ∧ Loaded m (RV.run n s)
```

- It is **total**: the native run reaches the exit, with no "resource limit" escape. jam-lean's
  $\Psi$ terminates (`runFuel_stepBound_isSome`), and the proof follows its measure (`step_measure_lt`).
- A second theorem states that `compile` returns `ok` for every blob up to the size limits. Invalid
  blobs give a panic-only module.
- **Sandboxing is a corollary, not a separate claim.** `Loaded` is preserved, and the relation
  fixes every native byte outside the PVM region and the context block.
- The relations `AtEntry` and `AtExit` play the role of bridges. They should be held to the bridge
  rules: projections with nothing computed, and each one determining the PVM state uniquely
  (injectivity). They need parent and Adam review before proof work (the "statement first" rule).

### 3.10 What is trusted

- **The ISA model's fidelity to the CPU.** Sail RISC-V is the official spec and tested against the
  architecture suite. For ARM64, sail-arm is derived from Arm's ASL; LNSym is co-simulated against
  hardware.
- **The CPU's conformance to its ISA,** including that it has the extensions we emit (Zbb).
- **The loader:** mapping the code read-execute, the icache flush (`fence.i` on RISC-V, `IC IVAU`/`ISB`
  on ARM64), reserving the 4 GiB region and the permission table, and establishing `Loaded`.
- **The OS:** it does not disturb the process's memory or registers between exits; preemption and
  signals restore state exactly. This is CakeML's interference oracle.
- **The ABI trampoline** between the Rust node and the native module (saving registers, the context
  block layout). It can later be proved against the ISA model too.
- As today: **rustc/LLVM, Charon, Aeneas and its standard-library models** (the recompiler runs as
  compiled Rust), and **Sail's translation to Lean** (a new trusted translator, like Aeneas).
- **Not trusted:** the encoder, the jump and entry tables, the gas constants, the bounds-check
  sequences. All are inside the proof.

---

## 4. Verified compiler vs translation validation

| | Verified compiler | Translation validation |
|---|---|---|
| What is proved | `compile` is correct for every program, once | each compiled program is checked equivalent before use |
| Where the work is | a proof per template plus the metatheorem | a checker. Either it runs in the Lean kernel per program (too slow for megabyte programs), or it is a Rust checker proved via Aeneas (a "verified validator") |
| Optimisations | each must be proved | free to change, as long as the validator accepts the result |
| Runtime cost | none | checking on every compile, in the node |
| Failure mode | none at runtime | the validator may reject: fall back to the interpreter |
| Fit for a template compiler | **excellent**: the proof is local per instruction | overkill: the validator would re-derive what the templates already know |

**Recommendation.**
- The core recompiler is a **verified compiler**. It is simple, emits code per instruction, and is
  proved once.
- Add a **proved validator** later for optimisations the templates cannot express, for example
  register allocation across blocks or merging gas checks: a Rust checker, proved via Aeneas, that
  validates an optimised block against its template output.
- This matches the literature: verified compilers for simple code (CakeML, Jitterbug), validation
  for aggressive, untrusted optimisers (seL4's gcc work, VeriWasm).

---

## 5. How to trust the recompiler itself

§3 and §4 are about the *emitted code*. This section is about the program that produces it: why
should the native code that runs come from a recompiler whose output satisfies `compile_correct`? There
are three ways. In all three the emitted code is proved against the ISA model in Lean, so the
template lemmas, the state relation and the metatheorem (§3.9) are the same. What differs is what
the theorem is *about*, and what must be trusted to connect it to the recompiler binary in the node.

### 5.1 The three options

**(1) Recompiler in Rust, proved via Aeneas.** (This is what §3–§4 assume.)
- *The theorem is about:* the Aeneas translation of the Rust `compile`.
- *Trusted to connect it to the binary:* rustc/LLVM, Charon, Aeneas and its standard-library
  models. This is exactly the trusted base README already states for every crate here; nothing new.
- *Effort:*
  - the template proofs, plus the usual Aeneas overhead: monadic `Result` code, scalar overflow
    side conditions, and bridges from Aeneas types to jam-lean's;
  - the compiler written in the restricted provable style.
  - Decoding, `ϖ`, `djump` resolution and gas are already, or will be, proved in `jam-pvm`, so the
    compiler reuses them for free (§6).
- *Fit with RV64 → ARM64:* good. The target-neutral core is shared Rust. Each ISA adds a Rust
  encoder and template table, proved like the RV64 ones. The node stays one Rust program.

**(2) Recompiler written in Lean, proved directly against the ISA model.** No Rust and no Aeneas.
- *The theorem is about:* the Lean function `compile` itself.
- *Trusted to connect it to the binary:*
  - Lean's code generator (Lean → C → a C compiler) and the Lean runtime;
  - every `@[extern]` and `@[implemented_by]` in the libraries the compiled code calls, whose C
    implementations are assumed to match their Lean definitions
    ([Lean FFI reference, v4.36.0](https://lean-lang.org/doc/reference/4.36.0/Run-Time-Code/Foreign-Function-Interface/);
    [Lean FFI dev notes](https://lean-lang.org/lean4/doc/dev/ffi.html): "ensuring consistency of
    both definitions is up to the user").

  Kernel axioms are unaffected: the three-axiom rule is about proofs, while this trust is about
  running compiled code.
- *Effort:* the lowest proof effort of the three.
  - There is no Aeneas layer, so no monadic translation, no overflow side conditions and no bridges.
  - The compiler can call jam-lean's own `Program.decode`, `isBlockStart` and `blockCost`. Their
    correctness is then *definitional*, and the `jam-pvm` refinement proofs aren't needed for the
    compiler at all.
  - jam-lean already shows the pattern of a fast compiled form proved equal to the spec
    (`@[csimp] psi_eq_psiFast`, `Fast/Basic.lean`).
- *Costs:*
  - Lean's compiler, runtime and `extern` C code join the trusted base. They are much less used as
    a compiler of production systems code than rustc.
  - The node must link the Lean runtime and call Lean from Rust through C, for the host functions,
    memory setup and the node itself.
  - Most importantly, this **changes what the repository delivers**: CLAUDE.md describes "provably
    correct Rust components". It is Adam's decision, not a design detail.
- *Fit with RV64 → ARM64:* as good as (1). The target-neutral core and the per-ISA encoders are all
  Lean.

**(3) An unproved recompiler plus a proved per-program checker** (translation validation).
- *The idea:* the recompiler can be anything (fast, optimising, written freely). Before running
  native code, the node runs a checker on (blob, native module). The checker accepts only if every
  block's native code matches the semantics, and on rejection the node falls back to the
  interpreter.
- *The theorem is about:* the checker. `check p m = true → compile_correct`-style simulation for
  that `m`. The recompiler binary needn't be trusted at all.
- *What the checker is written in:*
  - **Rust via Aeneas** (recommended if we go this way): the checker's trusted base is (1)'s. The
    checker decodes native bytes with a decoder proved against the ISA model's, and matches each
    PVM instruction's native code against the proved template, or symbolically executes it
    against `freeStep`.
  - **Lean, compiled:** the checker's trusted base is (2)'s.
  - **The Lean kernel itself** (`decide +kernel` on `check p m = true`): this trusts only the
    kernel, but it costs a kernel evaluation per program. It is plausible offline for a few fixed
    programs, and impractical for the node, which compiles arbitrary on-chain programs of up to
    32 MiB of code (`Blob.maxCodeSize = 2^25`).
- *Effort:*
  - The checker's proof needs the same template lemmas as (1), *plus* a native decoder proof.
  - The checker effectively runs the compiler backwards, so for template-only output it is (1)'s
    work plus a second program to maintain.
  - The gain is freedom to optimise without new proofs.
  - Runtime cost: a check on every compilation in the node.
- *Fit with RV64 → ARM64:* each ISA needs its own checker front end (decoder plus matching). The
  core of the simulation argument is shared, as in (1).

### 5.2 Comparison

| | (1) Rust + Aeneas | (2) Lean, direct | (3) Unproved compiler + proved checker |
|---|---|---|---|
| Trusted for the compiler binary | rustc/LLVM, Charon, Aeneas, its std models (already trusted) | Lean code generator, runtime, `extern` C code (new) | the checker's toolchain only: (1)'s or (2)'s, or just the kernel offline |
| Proof effort | templates plus the Aeneas layer; reuses `jam-pvm` | lowest: templates only, jam-lean functions reused directly | highest: templates plus a native decoder plus the checker |
| Optimisations | each needs a proof | each needs a proof | free |
| Runtime cost in the node | none | none | a check per compiled program |
| Changes what the repo delivers | no | **yes** (Lean components, not Rust) | no, if the checker is Rust |
| RV64 → ARM64 | shared Rust core; a per-ISA encoder | shared Lean core; a per-ISA encoder | a per-ISA checker front end |

### 5.3 Runtime glue outside the templates

The pieces around the templates are the same in all three options. Each is proved, or explicitly
trusted, as follows.

- **Entry and exit stubs** (native code).
  - The entry stub saves the platform's callee-saved registers, loads the 13 PVM registers and gas
    from the context block, sets the base registers ($B$, $T$, the djump table), and jumps through
    the entry table.
  - The exit stubs store the status, $\imath$, $\tilde\varrho$, the registers and gas back into the
    context block, restore the callee-saved registers and return.
  - The compiler emits these with the module, so they are **proved against the ISA model like
    templates**. `AtEntry` and `AtExit` (§3.9) are stated about the context block, not about
    registers inside the stubs.
  - The only trusted part is the call boundary itself: that Rust's `extern "C"` call into the
    module follows the platform ABI and that Rust reads the context block with the agreed layout.
- **The host-call loop** ($\Psi_H$). It is Rust in options (1) and (3), Lean in (2), and proved
  against jam-lean's `psiHFuel`.
  - The native call it makes cannot be translated by Aeneas: it is an `unsafe` call to a code
    pointer. It appears in the proof as an opaque function `run_native` with a **hypothesis** that
    it returns `psi p i gas ch ω μ` for a context related by `AtEntry`.
  - That hypothesis is discharged by `compile_correct` together with the trusted loader and ABI
    boundary. Under the repo's rules it goes in README's preconditions table, with its discharge
    stated.
  - The host functions read and write PVM memory through accessors over the native region.
    Accessors written over a slice view of the region can be proved via Aeneas against
    `Memory.read` and `Memory.write`. The raw pointer that produces the slice is part of the
    trusted loader.
- **Memory setup.**
  - Computing the initial image is pure and provable via Aeneas (or directly in Lean, in option
    (2)) against jam-lean's `standardInit` / `initialMemory`, and the permission table against
    `μ.pages`. That covers the page permissions, the RO/RW/stack/argument contents and the initial
    registers.
  - Trusted (the loader):
    - the system calls that reserve the 4 GiB region and the permission table;
    - copying the image in;
    - mapping the code bytes read-execute and flushing the instruction cache.

    These are small and tested (difftest on QEMU or hardware), not proved, as in CakeML, where code
    installation is a hypothesis (`code_installed`, [CPP 2017](https://www.cl.cam.ac.uk/~mom22/cpp17.pdf)).
- **Signals and preemption.** The OS must restore registers and memory exactly across preemption
  (§3.10). With explicit bounds checks the module raises no signals of its own, so no signal
  handler is in the trusted base.

### 5.4 Recommendation: unchanged

**Keep option (1) for the core recompiler, and use option (3), with the checker in Rust via Aeneas,
later for optimisations** (as §4 already recommends). The comparison does not change my mind:
- Option (1) adds nothing to the trusted base the repository already states, keeps the node in one
  language, and reuses the `jam-pvm` proofs that are already in progress.
- Option (3) costs more than (1) for template-only output, and pays off only once we want
  optimisations we don't want to prove.
- Option (2) is a real alternative. It would remove the Aeneas layer from the compiler's proofs,
  which is a genuine saving, and could be prototyped quickly because jam-lean's functions are
  directly callable. But it adds Lean's compiler and runtime to the trusted base and changes the
  project from Rust components to Lean ones. That trade is Adam's to make.

A cheap way to learn more: the M0 spike (§7) can prove one template against the ISA model with both
the Rust/Aeneas `compile` stub and a Lean `compile` stub, and report the difference in proof effort.

---

## 6. Reuse from the Rust interpreter work (`crates/jam-pvm`)

| Interpreter piece | Recompiler use |
|---|---|
| `decode`, `offset_at`, `skip`, opcode tables (`Refines.JamPvm.decode_spec`) | the compiler decodes with the same proved functions; nothing new to prove |
| `program::Program` and its bridges | the compiler's input type |
| ALU functions and the 29 `JamPvmAlu.<op>_spec` theorems | the jam-lean side of each ALU template lemma is the same jam-lean function; templates are proved against `PVM.Exec.threeRegAlu` directly |
| `gas.rs` (planned: block cost, proved = `blockCost`) | **essential**: the compiler emits its results as constants. Its correctness theorem is the only gas fact the native proof needs |
| `control.rs` (planned: $\varpi$, `sjump`, `branch`, `djump`) | the compiler resolves static targets and builds the djump table with these |
| `memory.rs` (planned) | the slow path's specification (`memoryException`) is shared. The native memory relation is new |
| `exec.rs` (planned $\Psi_1$, $\Psi$) and the host loop | the host loop $\Psi_H$ in Rust drives the native module instead of the interpreter. Same theorem shape, different inner engine |
| `jam-difftest`, `jam-vectors` | run the native code (under QEMU or on real RV64/ARM64) against the interpreter and jam-lean on the test vectors |

Only the emitted code needs the ISA model. The compiler, encoder, table builders and host loop are
Rust proved through Aeneas, using the pipeline that already exists.

---

## 7. Plan and estimate

Rough calendar, assuming the current multi-session setup (about five parallel children). Treat this
as an order of magnitude.

| Milestone | Content | Estimate |
|---|---|---|
| **M0 spike** | build Sail RV64 Lean (RV64IM+Zba+Zbb modules) at v4.36.0 in a `lean-isa/` package; AxiomCheck on it; prove `add_64` → `add` end to end with kernel-only tactics; measure the proof cost per instruction under the three-axiom rule. In parallel: LNSym and sail-arm `gen_lean` at v4.36.0 | 2 weeks |
| **M1 ISA layer** | a per-instruction summary lemma for each RV64 instruction we emit (about 40); a Rust encoder proved to produce bytes the Sail decoder maps back | 4–6 weeks |
| **M2 relation and metatheorem** | `Loaded`, `AtEntry`, `AtExit` (statement review first); a target-neutral theorem that per-instruction template lemmas imply `compile_correct`; the gas lemma via `psi_freeRun` | 4–6 weeks, overlapping M1 |
| **M3 templates** | ALU (reusing the ALU work), loads and stores with checks plus the slow path, branches and jumps, the djump table, `ecalli`, exits | 6–8 weeks |
| **M4 RV64 end to end** | `compile_correct` for all 139 opcodes; host loop in Rust; difftest on QEMU or hardware against the interpreter and vectors; audit | 3–4 weeks |
| **M5 ARM64** | model choice from M0; encoder; about 40 instruction lemmas; ARM64 templates; reuse M2 | 2–3 months |
| **M6 performance** | measure; then optional guard pages (needs Adam), cross-block register allocation and merged gas checks behind a proved validator | open |

**Biggest risks.**
1. **Kernel-only bit-vector proofs** (`bv_decide` excluded, decided by Adam 2026-11-29). Mitigation: per-instruction summaries
   proved once, `bv_omega`, reusing jam-lean's `Logic/Words` lemmas. Measure in M0.
2. **Sail-Lean maturity and Lean drift.** The backend is labelled experimental, needed a patch for
   v4.36, and could break on bumps. Mitigation: pin, commit the generated output, and keep a
   fallback of a hand-written subset proved equal to Sail per instruction.
3. **Elaboration cost of a 174k-line model** in every build. Mitigation: module restriction, a
   separate package, and caching the built oleans in CI.
4. **The top-level `step` of the Sail model may be opaque** (`partial` loops). Mitigation: state
   template lemmas over `execute` on decoded instructions plus a fetch-decode lemma. **Unconfirmed
   until M0.**
5. **The ARM64 model.** sail-arm may be too big for Lean; LNSym may lack instructions or diverge from
   Arm. Mitigation: the M0 spike decides, and differential tests against sail-arm's C emulator cover
   the instructions we use.
6. **Gas prerequisites.** The Rust `blockCost` proof (the gas child's area) must land first; the
   simulation is intricate.
7. **Performance of explicit checks.** Correct first, measured, then optimised under a flagged
   assumption.

**First concrete step.** M0, the spike above. It answers risks 1, 2, 4 and 5 before any design
commitment, and its outputs are numbers: build time, axioms, lines per instruction lemma.

**What parallelises without colliding** (by area, following the repo's per-crate layout):

| Child | Area | Depends on |
|---|---|---|
| ISA model | `lean-isa/` generation, pins, CI; RV64 summary lemmas | — |
| Encoder | `crates/jam-recomp-rv64/encode.rs` plus proofs | ISA model's decoder lemmas |
| Relation and metatheorem | `lean/Spec/Recomp`, `lean/Refines/Recomp/Core.lean` | statement review |
| Templates by opcode group | ALU, memory, control: separate files | relation fixed |
| Gas | `crates/jam-pvm/src/gas.rs` (existing area) | — |
| Runtime and tests | host loop, loader, ABI trampoline, difftest harness on QEMU | encoder |
| ARM64 spike | LNSym / sail-arm evaluation | — (early) |

---

## Open questions for Adam

**Decided (Adam, 2026-11-29):** `bv_decide` stays excluded. The three-axiom rule applies to
emitted-code proofs too, so they use kernel-checked tactics only. M0 measures the cost per
instruction.

1. **New trusted components.** Sail's Lean backend (a translator like Aeneas), the loader and icache
   flush, and the OS non-interference assumption. Add them to README's trusted base when work starts?
2. **ISA extensions.** Assume RV64 hosts have Zbb (fewer, simpler templates), or support plain RV64IM?
3. **ARM64 model.** LNSym (small, hardware-tested, Lean-native) or sail-arm (authoritative, huge),
   decided by the M0 spike?

## Unconfirmed items

- Whether the Sail RISC-V Lean model's top-level step loop is reasonable in proofs or `partial`.
- The smallest `SAIL_MODULES` set that builds; build time at v4.36.0 for our subset.
- Whether sail-arm's Lean output type-checks, and its size and build time.
- LNSym's exact instruction coverage.
- RISC-V M and ARM64 division edge cases as stated in §3.3 (from memory of the specs, to check
  against the models).
- FEAT_CSSC's architecture status (secondary source only).
- Apple silicon's 16 KiB page size (a secondary quote of a WWDC note).
- Person-year totals for CakeML, the seL4 binary verification, Jitterbug and Islaris.
- The 2024 verified rBPF JIT's authors and venue (Springer login redirect; not worked around).
- Arm's download pages and the ACL2 manual pages could not be fetched (redirect, 403); not worked
  around.
