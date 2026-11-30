# Handoff

State of the project for sessions picking up work. Update it before compacting a session.

## Goal (Adam, 2026-11-29)

**A block-import binary that is itself proved equal to jam-lean's `importBlock`**, running PVM
code through the proved ARM64 recompiler. Nothing is announced until this is done, including the
PVM results already on main.

The plan, in order (Adam, 2026-11-29):

1. **Aeneas first.** Prove block import's Rust equal to jam-lean through Aeneas, recompiler
   included. This makes Charon, Aeneas and rustc part of the trusted base for now.
2. **Binary next.** Prove rustc's ARM64 output equal to the Aeneas Lean, function by function,
   using LNSym. Chained with step 1, that gives binary = jam-lean, and removes Charon, Aeneas and
   rustc from the trusted base. A spike comes first, once step 1 is close.
3. **Crypto.** Crypto stays a parameter while building (`importBlockWith c`). Adam's position is
   that it should not stay a parameter in the end, so proved crypto replaces it before any
   announcement.

So that step 2 stays tractable, new Rust follows the cheap rules in `docs/binary-friendly.md`
(adopted, #85).

## What remains for step 1

- **Done on main:** the codec, collections, shuffle, trie/Merkle and erasure coding; the PVM
  interpreter (Ψ, Ψ₁, Ψ_H, Ψ_M); and the recompiler core and encoder.
- **Recompiler (pieces 2a–2d, 4, 5):**
  - ALU, memory, control, and charge/stubs templates, Lean and Rust;
  - the compiler proof (CompileSpec);
  - page-table memory (#72, then the swap into the interpreter);
  - the runtime (piece 4);
  - assembly, then an end-to-end audit.
- **Not started:**
  - the state-transition functions (Safrole, disputes, reports, assurances, preimages, statistics,
    authorisation, history, accumulation);
  - the accumulate host calls (refine and is-authorized run off-chain in guaranteeing, so they are not part of block import);
  - header and block validation;
  - assembling `importBlockWith c`.

## Scope: only what block import needs (Adam, 2026-11-29)

Work only on what `JAM.importBlockWith` (jam-lean `JAM/BlockImport.lean`) reaches.

- **Crypto it needs** (jam-lean `JAM/Crypto.lean`):
  - Ed25519, for disputes, assurances and guarantees;
  - the Bandersnatch VRF, for the seal and the entropy source;
  - the Bandersnatch Ring VRF and its ring root, for tickets and the epoch-change ring root;
  - Blake2b;
  - SHA-512, used inside Ed25519 and the Bandersnatch Thin/Ring VRF (hash-to-curve, challenges). It is taken through a `Sha512` trait while building and proved before any announcement (jam-lean `JAM/Sha512.lean`);
  - Keccak, for history and accumulation outputs;
  - SHAKE128, inside the Ring VRF transcript (taken as a trait while building; the hash child proves it after Keccak).
- **Not needed:**
  - BLS signatures (Beefy only, §18). The BLS12-381 curve and pairing ARE needed, because the Ring VRF verifies through them (jam-lean `JamCrypto/RingVerify.lean`);
  - erasure coding (off-chain; import checks only the shard count, and the done crate is kept);
  - refine and is-authorized (off-chain, in guaranteeing);
  - work-package, segment and audit handling;
  - Beefy.

Before starting a component, check that importBlockWith reaches it.

The recompiler is in scope (Adam, 2026-11-29). Block import runs accumulation's PVM code through the
proved recompiler, on the Aeneas path for now, with the binary path kept in mind.

## Next slots (Adam, 2026-11-29)

As the recompiler children finish, their slots go to these, in this order:

1. Safrole, with the Bandersnatch VRF and ring-VRF crypto. The ring VRF is the long pole, so it
   starts early.
2. Accumulation and its host calls.
3. Reports, guarantees and assurances, with Ed25519.
4. The smaller transitions: disputes, preimages, statistics, authorisation, history.
5. Blake2b and Keccak, then block decoding and header checks.

Revised (Adam, 2026-11-29): the first freed slot takes the ring VRF (item 1), and the second
takes the recompiler runtime (piece 4). After #84, the core child takes the end-to-end ARM64
theorem. Items 2 to 5 follow as slots free up, and the recompiler audit comes before any claim.

## Binary-proof spike moved early (Adam, 2026-11-29)

The next freed slot runs the binary-proof spike, ahead of item 5. Its target is the recompiler
runtime's trusted part: the native memory/exec crate and the entry trampoline, which Aeneas cannot
model. It proves their rustc-compiled ARM64 against the trusted contract via LNSym, and measures
the cost per function and LNSym's coverage of rustc output. Before that, the core child studies how
far the trusted part can shrink (Adam: "minimize further first").

## State as of 2026-11-30 05:10

Merge process: sequential. The parent pings each owner when the previous PR lands; the owner
merges main in, waits for all required checks, merges and reports. Main is branch-protected (Adam).

Merged overnight: the recompiler end to end on the Aeneas path (#122, #134, #141, #147: Ψ_M on the
native runtime, exact ı, gas-indexed `InvokeRefinesInv`), the trusted runtime proved at binary level
and hardened after the audit (#131, #148, #152, #154), benchmarks (#137, #150), Keccak (#127),
`Invoke` (#125), accumulation host calls (#116, #119).

Assignments (children, all tagged jam-lean):
- Core: outer accumulation. psi_a, acc_one, acc_par proved; acc_seq in progress (fuel u128). Audit
  fixes M1 (BalanceBound derived from SeqFits), M2 (EntriesFit state bound), m1-m3 applied.
- Accumulation: #133, #128, #142, #151, #153 (host calls and AccHandler, proved); conservation
  (merge half proved; per-run half blocked on the decision below); then the deposit-threshold route
  (ThresholdInv + FootprintInv + itemDeposit >= 2 bound per-account entries; required before any
  end-to-end claim).
- Block import: #135; staged prefix, StatsBound, no-other-stage-moves-balances proved; owns the
  accumulate STF top level (statement approved; AccStatsFit to discharge before the claim);
  check_state_inv; genesis.
- Small STFs: #117, #121, #129, #132, #146, #123, vectors PRs; State.serialize about half proved.
- Hash: #126, #138 (Blake2b sweep), #139 (SHA-512), #140 (SHAKE128), #136 (header codec);
  Header::hash and Extrinsic proved locally.
- Crypto: #115, #143, #144, #145 (ring verify proved); real BsVrf/BsRing instances proved locally
  against `JAM.crypto s` (safrole_real, seal_valid_real).
- Binary spike: #155 (PolkaJam probe, black box; accumulation audit report); audits.

Open decisions for Adam:
- jam-lean's `checkId` fuel lets `new` overwrite an existing account once about 2^32 ids are
  taken, and with it supply can rise (a concrete counterexample; GP's unbounded check is fine).
  Options: (a) fix jam-lean's `new` to refuse when no free id is found; (b) a named hypothesis
  "no `new` in the round exhausts checkId's fuel". Recommended: (b) now, (a) as the fix.
- Make "native recompiler vs interpreter (arm64)" a required check.

Decisions since 2026-11-30 01:10 (Adam may overturn any):
- BsVrfRefines/BsRingRefines guarded by input-length bounds (unsatisfiable otherwise); seal_valid
  gains one physical bound.
- Gas-indexed handler invariant (#147); hxf/hpv discharged by gas in HInv; XCap kept as physical
  capacity (entries < 2^63 per account at each Ψ_A start), to be discharged by the deposit route.
- BalanceBound = total issuance < 2^64 is an economic assumption on the genesis/pre-state.
- i128 gas and u128 fuel in Δ+ (jam-lean's Int and unbounded round count).
- Recompiler audit (docs/audits/recompiler-2026-11-30.md) and accumulation audit
  (docs/audits/accumulation-2026-11-30.md): no soundness or vacuity defects; fixes applied or routed.
- Benchmarks (arm64): recompiler 7-17 Ggas/s; accumulation at G_T 1.0-2.3 s (16-39% of the slot);
  Ed25519 0.66-1.33 s per block; the interpreter is about 150x too slow.
- Findings recorded internally: F8 (jam-lean checkId fuel artifact), R1 (Rust credit-sum order,
  caught by the psi_a proof).

## Open items noted

- `Layout.CodeHas` hard-codes 4-byte alignment (#84). Both ARM64 and RISC-V have 4-byte
  instructions. x86 will need a per-ISA alignment field instead.
- New Rust follows the cheap rules in `docs/binary-friendly.md` (adopted, #85). The costly
  rules are decided at the binary-proof spike.

## Standing decisions (Adam)

- **ARM64 first, against LNSym.**
  - LNSym is extended in the fork ascrivener/LNSym, on its `main` branch.
  - Its additions are cross-checked against sail-arm and against hardware (the ARM64 runner).
- **Kernel-only tactics:** no `bv_decide`, `native_decide` or `bv_check`.
- **Recompiler decisions:**
  - D1: memory is related up to `Equiv32`.
  - D2: ı is a u64 at the boundary.
  - D3: the native call is a trusted hypothesis. The trampoline sets X20–X24, with X24 holding
    the exit address (A1).
  - D5: the trusted-base additions in the README.
- **The interpreter is kept,** fully proved.
- **Parallel sessions:** at most 7 children.

## Where things are

Branches and PRs in flight are listed in each child's handoff note:

- core: §10 of `docs/recompiler-core.md`;
- ALU: `docs/recomp-alu-handoff.md`;
- page memory: a comment on #72;
- LNSym: `PVMDiff/HANDOFF.md` on the fork's `diff-sail` branch;
- outer accumulation (Ψ_A, Δ*, Δ+) and the deposit route: `docs/outer-accumulation-handoff.md`.
