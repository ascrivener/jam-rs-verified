# Benchmarks

How fast is the proved code? `crates/jam-bench` times it, and `.github/workflows/bench.yml` runs it
by hand (Actions → Benchmarks) on GitHub's ARM64 runner (`ubuntu-24.04-arm`). The recompiler
targets ARM64. Assignment: Adam, 2026-11-29.

## What runs

There are two builds of the same harness:
- **Proof profile:** the pinned nightly with `lean-isa/BinarySpike/build.sh`'s flags (opt 2,
  codegen-units 1, panic = abort, overflow checks on, no auto-vectorisation, no cross-crate
  inlining). This is the code the binary proofs are about.
- **Release defaults:** stable `cargo --release`, for contrast.

Each row is a median over batches, after a warm-up, and is given as absolute time and as a share of
JAM's 6 s slot. The rows marked **reference** time an outside crate (`blake2`, `sha2`, `sha3`) for
comparison. They are not our code and not in any proof.

| Row | Implementation | Status |
|---|---|---|
| Blake2b-256 (64 B, 1 KiB, 1 MiB) | `jam_hash::Blake2b` (proved) and the `blake2` crate as reference | measured |
| Keccak-256, SHA-512 | reference only | ours added when #127 and the SHA-512 branch merge |
| Ed25519 verify (ZIP-215) | `jam_ed25519::verify` (proved), with SHA-512 from the `sha2` crate | measured |
| Thin VRF verify, ring VRF verify | — | added when #115 and the BLS12-381/ring branch merge |
| Trie root (10^3 to 10^5 entries) | `jam_trie::root` (proved) | measured |
| PVM ALU loop, interpreter | `jam_pvm::exec::psi` (proved) | measured |
| PVM ALU loop, recompiler | `jam_recomp_rt::host_loop::psi_h_native` on `jam_recomp_native::NativeRuntime` (execution only; compile + install timed separately; gas checked equal to the interpreter's) | measured on ARM64 |

**Per-block estimate** (full size, worst case):
- 2046 Ed25519 verifies (assurances, V = 1023; guarantees, 3 × C = 1023);
- 16 ring VRF verifies (tickets);
- 2 thin VRF verifies (seal and entropy);
- accumulation at 𝖦_T = 16.45 × 10⁹ gas (GP v0.8.1). The paper sizes 𝖦_T as 3.5 s of reference
  hardware, i.e. 4.7 Ggas/s.

The accumulation row uses the ALU loop's gas rate. That rate stands in for a real accumulation
workload until one is available.

## PolkaJam (phase 2)

Phase 2 times full-block import on the davxy traces, ours against PolkaJam, on the same runner.
PolkaJam is used only as a black-box released binary:
- it is downloaded inside the workflow;
- only its `--help` output is read, to learn how to feed it a block or trace;
- it is timed on the same inputs.

Its source and design documents are never read, and nothing is copied (CLAUDE.md, "Source").

`.github/workflows/polkajam-probe.yml` (Actions → PolkaJam probe, ARM64) does the first step: it
downloads the release asset, lists the archive's file names, and runs each executable with `--help` and
each listed subcommand with `--help`, and the REPL with its own `help`. Nothing else in the archive is
opened.

**What the probe found** (nightly-2026-11-30, Linux aarch64; runs 46364071091 and 46402009485):
- `polkajam` has no subcommand that imports a given block, state or trace, and none for the fuzzer
  protocol. Its subcommands are `gen-spec`, `dump-spec`, `gen-keys`, `list-keys`, `benchmark`,
  `benchmark-gas` and `run`, which starts a networked node.
- `polkajam-repl` never reaches a prompt outside PolkaJam's own source tree. On start it writes a
  genesis block, then tries to build the `jam-bootstrap-service` blob with `cargo` and panics
  ("could not find `Cargo.toml`"). That happens with and without a terminal. We may not use its
  source tree, so the REPL is unusable here.
- The other executables (`jamt`, `jamtop`, `polkajam-testnet`, `corevm-*`,
  `jam-telemetry-dumper`) are clients of a running node or tools for running nodes.

**So there is no like-for-like head-to-head.** As the parent session decided on 2026-11-30, phase 2
reports our block-import times against the paper's budget instead: 𝖦_T as 3.5 s of reference
hardware, inside JAM's 6 s slot. A PolkaJam dev-network throughput figure (`polkajam-testnet`, or
`polkajam run --chain dev`) may be added later as clearly labelled context only. It is a different
workload on PolkaJam's own chain, and it is not run until it is needed.

## Results

The run summary of each workflow run holds the tables. They are copied here when a run is used for a
claim, together with the run's URL and the machine line.
