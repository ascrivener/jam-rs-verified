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

## State as of 2026-11-30 01:10

Merge process: merges are sequential. The parent pings each owner when the previous PR lands;
the owner merges main in, waits for all required checks, merges and reports. Main is
branch-protected (Adam, 2026-11-29). A GitHub merge queue (needs `merge_group:` in ci.yml) is
suggested to Adam but not set up.

Assignments (children, all tagged jam-lean):
- Core: outer accumulation Ψ_A (Δ1 via `Invoke`, Δ*, Δ+, ready queue, STF top level),
  `psiM_sim`; open PRs #141 (exact ı), #147 (`HostRefinesWithInv`/`InvokeRefinesInv`, both
  instances). Ψ_M on the native runtime is on main (#134).
- Accumulation: host calls PR6 (transfer, query, solicit, forget, provide), then `AccHandler`
  plus `acc_handler_sim` (unblocks Ψ_A), then the conservation theorem discharging `AccFits`
  from `BalanceBound`. Open: #119, #133 (types), #128, #142.
- Binary spike: #137 (benchmarks), #148 (native runtime plus the arm64 differential CI job),
  then the audit's trusted-runtime hardening (M1, M2, m1-m6), then the PolkaJam black-box
  timing comparison after assembly (Adam: compare with PolkaJam; binary only, no source).
- Crypto: #115, #143 (oracle), #144 (BLS12-381 + ring root), #145 (ring verify, proved); then
  `jam_hash::{Sha512, Shake128}` corollaries, then the real BsVrf/BsRing instances in a new
  jam-safrole module (`BsRing` takes `&self`).
- Block import (ex-reports): #135; State/Chain/BlockError as components land;
  `StateOrderInv ∧ BalanceBound`; staged prefix lemma; StateInv preservation; genesis lemma;
  `StatsBound` preservation; final block-level trace vectors.
- Small STFs: #117, #121, #129, #132, #123, #146 (audit fixes), vectors PRs; `State.serialize`
  (about half proved). Ran the independent recompiler audit
  (`docs/audits/recompiler-2026-11-30.md` via #146).
- Hash: #126, #138 (Blake2b sweep), #139 (SHA-512), #140 (SHAKE128), #136 (header codec),
  then `Header::hash` / `Extrinsic::hash` in jam-block.

Decisions since 2026-11-29 21:10 (Adam may overturn any):
- Entry point takes a decoded block (Adam). Raw-bytes decoding is a possible later addition.
- Recompiler trusted clause: `NativeCallAt` (state-indexed, data bases existential per call,
  `CalledCtx`, djump and call-address premises, `ModOK`) and `NativeRuntime′` (install returns
  code base and exit). The trampoline saves SP in ctx word 20. OS facts: (a) region non-overlap,
  (b) the trampoline frame disjoint from the writable region. install aborts on mmap failure.
- Audit fixes adopted: `BasesOK` narrowed to the full 22-word ctx and `codeBase % 4 = 0`; CI
  regeneration and diff of the proved machine words before any binary-level claim.
- `BalanceBound` = total balance below 2^64, in `lean/Spec/JamAccumulate/Balance.lean`, one
  definition. `SelfInv` (caller's account exists) is established by Ψ_A and preserved by every
  host call. `AccFits` (supply recursion over jam-lean's run) is discharged by conservation.
- `StatsBound` is part of StateInv, and must be preserved by import, not time-limited.
- Crates proved outside Aeneas declare `extract = false` plus a checked `proved_in`.
- Benchmarks: jam-bench (harness), run on the free arm64 runner. First numbers (x86, rough):
  interpreter about 18 Mgas/s against the 4.7 Ggas/s GP sizes for; Ed25519 0.6-1.7 s per block.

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
- LNSym: `PVMDiff/HANDOFF.md` on the fork's `diff-sail` branch.
