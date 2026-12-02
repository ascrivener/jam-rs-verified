# Where jam-rs-verified's `import_block` spends its time (2026-12-02)

A measurement of jam-rs-verified (GitHub ascrivener/jam-rs-verified, `main` at `b3804aa`), to choose a
first optimisation target. Every optimisation there must later be proved equal to the code it
replaces, so this report also estimates the proof effort. Only measurements were made: no
production code changed and no PR was opened. The two prototypes below lived in a throwaway
worktree.

**Headline.** Over the 1000 v0.8.1 trace blocks:
- `import_block` takes 44.8 s, which is 88 % of the replay.
- **Accumulation is 61 % of the run. Almost all of it is PVM overhead, not executing
  instructions:**
  - the GP v0.8.1 gas-cost pipeline simulation is **35 %** of the run (40 % of
    `import_block`), because `charge_gas` re-simulates a basic block every time it is entered;
  - `grow_heap`'s page count is **14 %** (16 %).
  - Decoding and executing instructions is only 5 %.
- Crypto is about 25 %:
  - ring VRF verification (tickets), 13 %, almost all of it recomputing the Miller-loop lines of
    two fixed G2 points;
  - the ring root at epoch changes, 6 %;
  - thin VRF, 3 %;
  - Ed25519, 3 %.

A prototype that memoises the block cost gave 1.7×, with all 1000 roots unchanged. Adding a fast
page count gave 2.6×.

**Recommendation: memoise the gas block cost (`ϱ^Δ` per basic-block start) first.** About 3–5
days for code plus proof.

## Setup and how to rerun

- **Machine:** Apple M3 (8 cores), macOS 26.6.2, stable Rust. The release profile is the
  workspace default; this is not the proof profile.
- **Traces:** jam-test-vectors#117, head `af66762` (`scripts/fetch-traces.sh`): 8 traces, 1000
  blocks, every block accepted. The test runs serially on one thread.
- **Baseline run** (step 1, unmodified):
  ```bash
  JAM_TRACES_V081="$(scripts/fetch-traces.sh)" cargo test --locked --release -p jam-vectors --test traces -- --ignored --nocapture
  ```
  It took 47.85 s inside the test (51.2 s wall, with the build cached), and all 1000 blocks
  matched the trace roots.
- **Per-block timing.** I used a scratch copy of `crates/jam-vectors/tests/traces.rs`. It wraps
  `import_block` in an `Instant`, and it times each `psi_m` invocation and each host call inside
  `LogInterp`/`LogHost`. It prints one line per block:
  `PROF,<block>,import_ms,pvm_ms,host_ms,srs_parse_ms,invokes,gas_used,tickets,guarantees,assurances,preimages,epoch_mark,block_len`.
- **Profiler.** `samply` is not installed, and `xctrace` needs full Xcode (`xcrun` cannot find
  it), so I used macOS `sample` with frame pointers. Nothing was installed.
  ```bash
  RUSTFLAGS="-C force-frame-pointers=yes" CARGO_PROFILE_RELEASE_DEBUG=line-tables-only \
    CARGO_TARGET_DIR=/tmp/tgt-fp cargo test --locked --release -p jam-vectors --test traces --no-run
  JAM_TRACES_V081=... /tmp/tgt-fp/release/deps/traces-<hash> --ignored --nocapture & \
    sample $! 120 1 -mayDie -fullPaths -file sample.txt
  ```
  - The worker thread produced 43,021 samples at 1 ms.
  - The frame-pointer build with timers took 50.9 s, against the baseline's 47.85 s (about 6 %
    overhead).
  - A small script turns `sample`'s call tree into collapsed stacks. Each stack is then put in the
    first category whose frame it contains (the rules are in the table below).
  - The script, and the prototype diff with the timing patch, are in the session notes folder
    (`profiling-2026-12-collapse.py`, `profiling-2026-12-prototype.diff`). Ask for them if they are
    needed in-repo.
- **Accuracy.** These are single runs on a laptop that other work was using at the same time. Treat
  the per-category shares as ±2 points and the timings as ±5–10 %.

## Per-trace and per-block numbers

`import_block` time only: the harness's decode and round-trip checks are left out. Each cell is
total / median block / slowest block. The baseline column is from the instrumented build.

| Trace (blocks) | Baseline | + gas memo | + gas memo + page count |
|---|---|---|---|
| fallback (100) | 0.46 s / 1.7 ms / 39 ms | 0.44 s / 1.6 / 38 | 0.45 s / 1.7 / 37 |
| fuzzy (200) | 16.89 s / 50 ms / **777 ms** | 8.56 s / 37 / 152 | 4.37 s / 18 / 88 |
| fuzzy_light (200) | 4.20 s / 16 / 72 | 3.30 s / 14 / 64 | 1.96 s / 7.7 / 43 |
| preimages (100) | 3.38 s / 37 / 116 | 1.62 s / 18 / 58 | 0.88 s / 6.6 / 43 |
| preimages_light (100) | 2.28 s / 26 / 64 | 1.63 s / 19 / 55 | 0.77 s / 5.4 / 52 |
| safrole (100) | 6.91 s / 51 / 184 | 6.50 s / 47 / 178 | 6.48 s / 47 / 173 |
| storage (100) | 7.50 s / 55 / 346 | 2.31 s / 25 / 72 | 1.29 s / 9.6 / 51 |
| storage_light (100) | 3.19 s / 21 / 111 | 1.87 s / 15 / 70 | 0.84 s / 5.1 / 43 |
| **All (1000)** | **44.8 s**; median 25 ms, p90 117, p99 305, max 777 | **26.2 s** (1.7×); median 17, p99 139, max 178 | **17.0 s** (2.6×); median 7.3, p99 139, max 173 |
| Whole test (wall, in-test) | 47.85 s (uninstrumented) | 31.9 s | 22.7 s |

Both prototypes keep all 1000 post-state roots equal to the traces'.

**Baseline by block kind** (mean `import_block` ms, number of blocks):

| Kind | n | Mean ms | Of which outside the PVM |
|---|---:|---:|---:|
| Guarantees + accumulation | 405 | 65.6 | 6.2 |
| Accumulation only | 79 | 65.7 | 6.2 |
| Tickets (no accumulation) | 60 | 97.8 | 97.8 |
| Epoch change + tickets | 8 | 123.6 | 123.6 |
| Epoch change + guarantees + accumulation | 33 | 98.1 | 42.9 |
| Epoch change only | 26 | 39.6 | 39.6 |
| Empty (assurances only) | 300 | 2.8 | 2.8 |

**Which blocks are slowest, and why:**
- **Accumulation blocks dominate:** 525 blocks, 32 s of the 44.8 s.
  - The 12 slowest blocks all accumulate: `fuzzy/00000159`, `…194` and `…169` take 755–777 ms
    each.
  - Each of those three spends ≈ 10 M gas, the whole 𝖦_A of the trace chain. The PVM ran at
    **25 Mgas/s without host calls**, or 16.6 Mgas/s with them.
- **Ticket blocks are next.** 132 tickets cost 5.5 s, so one ring VRF verification takes
  **≈ 42 ms**.
- **Epoch changes add ≈ 40 ms** for the ring root, a 512-point domain on the tiny chain.
- **Empty blocks cost ≈ 2.7 ms.** Most of that is the pre-state root plus 2–3 Ed25519 assurance
  verifications.
- **After both prototypes, ticket blocks are the slowest kind:** safrole now takes 6.5 s of the
  17 s.

Other per-operation costs from the run:
- Ed25519: ≈ 0.21 ms per signature (about 5,800 in all).
- Thin VRF: ≈ 0.66 ms per verification.

## Split by category (baseline, sampling profile)

| Category (first matching frame) | Samples (ms) | % of run | % of `import_block` |
|---|---:|---:|---:|
| Test harness only: state decode/round-trip/root checks, per-block SRS re-parse (1.2 s), file reads | 5171 | 12.0 % | — |
| **PVM: gas block-cost simulation** (`gas::block_cost_opt`, under `charge_gas`) | 15069 | **35.0 %** | **39.8 %** |
| **PVM host: `grow_heap` page count** (`count_writable`, one `Mem::writable` per page) | 6060 | **14.1 %** | **16.0 %** |
| PVM host: other host calls (mostly inlined `grow_heap`/`heap_bounds`; checkpoint) | 2653 | 6.2 % | 7.0 % |
| PVM: instruction decode and execution, memory, blob parse and init | 2165 | 5.0 % | 5.7 % |
| Accumulation outside the PVM (partial-state clones, queues, integration) | 529 | 1.2 % | 1.4 % |
| Crypto: ring VRF verify (`jam_ring::verify`; pairing 11 %, of which Fq inversion 10.5 %) | 5491 | 12.8 % | 14.5 % |
| Crypto: ring root at epoch change (`jam_ring::root`, G1 MSM) | 2486 | 5.8 % | 6.6 % |
| Crypto: Bandersnatch thin VRF (seal, entropy) | 1326 | 3.1 % | 3.5 % |
| Crypto: Ed25519 (assurances, guarantees) | 1241 | 2.9 % | 3.3 % |
| State root 𝓜_σ inside `import_block` (Blake2b trie) | 755 | 1.8 % | 2.0 % |
| Other: codec, extrinsic hash, STF glue | 75 | 0.2 % | 0.2 % |

The categories the brief asked about:
- **PVM.** The interpreter is the only backend. The trace harness and `jam-rs-target` both use
  `jam_accumulate::invoke::Interp`. The ARM64 recompiler is not wired into `import_block`, and it
  was dropped per Adam (2026-12-01 bench note).
- **Erasure coding.** None. It is not part of the block-import STF: a work report carries only the
  erasure root as a hash.
- **BLS.** It appears only as the BLS12-381 pairing and MSM inside the ring VRF and ring root
  (above). There are no BLS signatures in block import.
- **Hashing.**
  - Blake2b is spread across the state root, host calls and the harness (about 7 % of samples
    self time, overall).
  - Keccak is negligible.
  - SHA-512 sits inside Ed25519 and the VRFs.
- **Codec.** About 0.2 % inside `import_block`. The harness's own decode and round trip is ≈ 3 %.
- **Accumulation's sequential rounds.**
  - Outside the PVM, accumulation is 1.2 %.
  - Inside the PVM, an accumulating block makes 3.3 `Ψ_M` invocations on average, so running
    services in parallel could save at most the PVM share.
  - After the two fixes below, that share is 3.9 s of 17 s. Parallel accumulation is not where the
    time is today.

## The top three hotspots, and what a faster version would be

### 1. Gas block cost recomputed at every block entry (40 % of `import_block`)

**What happens now.**
- `jam_pvm::exec::step` calls `gas_charge::charge_gas` on every instruction.
- When the charged flag is clear, which is at every basic-block entry and so at every loop
  iteration, it calls `gas::block_cost(prog, block_start_of(prog, i))`.
- That runs the GP v0.8.1 §A.9 pipeline simulation 𝔛 for the whole block: a reorder buffer of
  `RobEntry`s with heap `deps` vectors, `decode_instr`, `eval_cost` and so on.
- Nothing is cached, so a hot loop re-simulates the same block on every iteration.

**Faster version.** Memoise `ϱ^Δ` per block start, for one `Ψ` run.
- Create the cache once per `psi`/`psi_h_star` call: `cache = vec![0u64; code.len() + 1]`, an
  Aeneas-modelled constructor.
- Thread it through `run_loop`, `step` and `psi_h_run` as an owned `Vec<u64>` moved through the
  loop. Do not use `&mut`, `RefCell` or `thread_local`: the prototype used a `thread_local`
  purely to measure, and Aeneas cannot model it.
- `charge_gas_cached` reads `cache[s]`; if that is 0 it computes `block_cost(prog, s)` and stores
  it.
- 0 can serve as "unknown" because `block_cost ≥ 1` always (it returns `max(c − 3, 1)`, or 1
  when undefined).

**Measured gain** (prototype): `import_block` 44.8 → 26.2 s, worst block 777 → 178 ms. Interpreter
throughput without host calls went from 25 to 153 Mgas/s.

**Proof** (moderate; the easiest of the three):
- **Invariant:** `CacheOK prog cache := cache.length = |c| + 1 ∧ ∀ j, cache[j] ≠ 0 →
  cache[j] = block_cost prog j`.
- **New lemma:** `charge_gas_cached` gives `charge_gas`'s result and keeps `CacheOK`. The proof
  is a case split, then the existing `Gas.block_cost_spec` and `charge_gas_spec` (51 lines today).
- **Restate `step_spec` and `run_loop_spec`** (`lean/Refines/JamPvm/Exec.lean`) and `PsiH.lean`
  with the extra argument and the invariant carried through. These are mechanical edits to proofs
  that already go step by step.
- **Unchanged:** the jam-lean side, and every theorem above `psi` (`psi_m`, accumulation,
  `import_block_spec_interp`).
- **Also needed:** the difftest and mutation tests (`jam-difftest`, `mutants.yml`) pick up the
  new function and need a run.
- **Nothing Aeneas cannot model:** an owned `Vec<u64>` with index and update.

**Effort:** code ½ day; proof 2–4 days; difftest, mutants and docs ½ day. **3–5 days in all.**

### 2. `grow_heap` counts writable pages one `Mem::writable` call at a time (16–20 % of `import_block`)

**What happens now.**
- `host_grow_heap` calls `count_writable(m, a, b)`, which makes one `writable` query for every
  page in `[a, b)`. That is up to 2²⁰ queries per call.
- The sampled 16 % is the inlined `writable` alone. Counting the inlined loop and
  `heap_bounds` too, it is closer to 20 %.
- `docs/jam-accumulate.md` already lists this as a known hot spot, to be replaced by a proved
  `count_writable_pages`.

**Faster version.**
- Add a method `count_writable_pages(a, b)` to the `Mem` trait. Its default implementation is
  today's loop, so other `Mem` instances keep working unchanged.
- Override it for `memory::Memory`. Walk the two-level `perm_dirs` and skip a whole directory of
  1024 pages whenever it is `Slot::Empty`.

**Measured gain** (prototype, on top of #1): 26.2 → 17.0 s; host-call time 9.7 → 0.6 s.

**Proof:**
- `MemOK` (`lean/Bridge/JamPvm/Mem.lean`) gains one clause: `count_writable_pages` equals the
  count.
- The default method meets that clause by the existing `count_writable_loop_spec`.
- `Memory`'s override needs its own loop proof over the directory table, using `MemInv`: an empty
  directory means no accessible page.
- Because the `MemOK` contract changes, the change touches `Bridge` and every `MemOK` instance.

**Effort:** code ½ day; proof 2–3 days.

### 3. Ring VRF verification recomputes the Miller-loop lines of two fixed G2 points (14.5 %; 32 % after #1 and #2)

**What happens now.**
- `jam_ring::verify::kzg_ok` calls `pairing::pairing_check` on two pairs whose G2 points are
  always the SRS's `g2` and `τ·g2`.
- `pairing::miller` calls `pairing::lines(q)` for each pair. That walks the affine doubling and
  addition chain of `q`, with one `fq2::inv` (`fq::inv_euclid`) per step.
- In the profile, `lines` is 4,475 of the pairing's 4,726 samples (95 %), and inversion alone is
  10.5 % of the whole run.
- One verification costs ≈ 42 ms. On a full chain that would be 16 tickets, ≈ 0.7 s per block.

**Faster version.** `lines(q)` depends only on `q`, so compute it once:
- compute the two line tables `lines(g2)` and `lines(τ·g2)` when the ring instance is built,
  i.e. once per SRS (the target parses the SRS once);
- pass them to a `miller_prepared(p, ls)`, which is `miller`'s loop with `ls` given.

This should remove most of the ≈ 42 ms per ticket. That is estimated from the profile, not
prototyped: the remaining Miller loop evaluation and final exponentiation are ≈ 5 % of the
pairing.

**Proof: cheap.**
- `miller_prepared p (lines q) = miller p q` follows by unfolding: `miller` is literally `let ls
  := lines q in <loop>`.
- The ring instance carries the invariant `prep = (lines g2, lines τg2)`. It holds by
  construction, and the existing `kzg_ok` and `ring_proof_ok` specs are rewritten with that
  equation.
- **Effort:** code ½ day; proof 1–2 days.
- **Statement change:** the `Ring` instance gains a field, and its well-formedness hypothesis
  (`hSrs` / ring well-formedness) gains `prep = lines …`. That is a hypothesis about how the
  instance was built, not about the paper. It still needs Adam's sign-off under the "changes what
  a theorem assumes" rule, but it is discharged by construction in `jam-rs-target`.

**Harder alternative, not recommended:** projective Miller coordinates.
- The projective line values differ from the affine ones by 𝔽_q² factors. Only final
  exponentiation removes them, so proving the two equal needs field algebra that this setup does
  not have.
- **Effort:** 1–2+ weeks. Precomputing the lines makes it moot here.

Not first, because it is a smaller share than #1. It is the natural third step, and the main
remaining cost on ticket blocks after #1 and #2.

### Not first, and why

- **Parallel accumulation, or parallel Ed25519 and ring verifies:**
  - The Ed25519 and ring verifies, and the services within one accumulation round, are
    independent, so they parallelise well.
  - But Aeneas cannot model threads. It would need a small trusted primitive, for example
    `par_map : (f : A → B) → Vec A → Vec B`, with a stated contract (`par_map f xs = xs.map f`
    for pure `f`) that is axiomatised in Lean and justified outside it. That is a new trusted
    assumption in the headline theorem, and it is Adam's call.
  - It also needs `Send` and `Sync` on `Invoke` and `Host` state.
  - On these traces it would gain at most the PVM share (3.9 s of 17 s after #1 and #2) and the
    ticket verifies. It is worth doing only after #1 and #2, and only for the full-size chain.
- **Ring root at epoch change** (6.6 %): the MSM is already Pippenger. Little to gain without
  faster field arithmetic.
- **The state root** (2 %), **codec** (0.2 %) and **accumulation outside the PVM** (1.4 %) are not
  worth the proof cost now.
- **The harness re-parses the SRS for every block** (1.2 s per run). This is test-only:
  `jam-rs-target` parses it once and copies it. It is cheap to hoist in the test, and no proof is
  needed.

## What "fast enough" means

**For a fuzzer target** (tiny chain: 𝖦_A = 10 M, 𝖦_T = 20 M):
- **Today:** about 21 blocks/s on the traces (48 s per 1000 blocks), worst block 0.78 s. The
  minifuzz example sessions take 3.6 s and 6.5 s natively (2026-12-01 bench note).
- **In a three-way differential run with jam-lean** (≈ 8.6 blocks/s), jam-rs-verified is already
  not the bottleneck.
- **Alone, or against PolkaJam,** coverage scales with blocks per second. A reasonable bar is:
  - every block under about 0.2 s, including the worst case, where a block's accumulation spends
    the whole 𝖦_T = 20 M at 25 Mgas/s ≈ 0.8 s today;
  - an import rate of at least 50 blocks/s.
- **#1 and #2 together reach that bar:**
  - 1000 blocks in 17 s of import, ≈ 59 blocks/s;
  - p99 139 ms, max 173 ms;
  - a full 𝖦_T of 20 M gas at about 130–150 Mgas/s, ≈ 0.15 s.
- So **the memo alone (1.7×) plus the page count (2.6× in all) makes it a good fuzzer target**, and
  nothing parallel is needed.

**For a live chain** (full parameters, 6 s slot):
- **Accumulation.** 𝖦_T = 16.45 × 10⁹ gas. The paper sizes this as 3.5 s on reference hardware, so
  ≈ 4.7 Ggas/s.

  | PVM | Throughput | Worst-case accumulation |
  |---|---|---|
  | Today's interpreter | 25 Mgas/s | ≈ 660 s, 190× over |
  | After #1 | ≈ 150 Mgas/s | ≈ 110 s, still about 30× over |

  No proved interpreter optimisation closes that gap. **A live chain needs a recompiler-class PVM**
  (the ARM64 recompiler that was dropped), with parallel accumulation on top.
- **Crypto at full size.** These are estimates from the per-operation costs above, all
  single-threaded:

  | Work per block | Count | Time |
  |---|---|---|
  | Ed25519 verifies | 2046 | ≈ 0.43 s |
  | Ring VRF verifies | 16 | ≈ 0.67 s |
  | Thin VRF verifies | 2 | ≈ 1.3 ms |
  | Ring root over a 2048-point domain (epoch change) | 1 | ≈ 0.15–0.2 s, extrapolated from 40 ms at 512 points |

  That fits in a 6 s slot without parallelism. Parallelism (8 cores) would cut it to about 0.15 s,
  at the cost of the trusted primitive above.
- So the order is the same for both uses: **#1 now**, then #2. Fuzzing needs nothing more. A live
  chain later needs a recompiler-class PVM and parallel accumulation, plus a decision on the
  trusted parallel primitive.

## Recommendation

**First target: memoise the gas block cost `ϱ^Δ` per basic-block start, within one `Ψ` run** (#1).

- It is 40 % of `import_block` time, and the prototype measured 1.7× overall with all trace roots
  unchanged.
- The code change is small (≈ 30 lines), and it touches one stage: `charge_gas`, plus threading the
  cache through `run_loop`, `step` and `psi_h_run`.
- The proof is a cache invariant on top of the existing `block_cost_spec` and `charge_gas_spec`,
  with no new trusted primitives and nothing Aeneas cannot model.
- **Estimate: 3–5 days for code plus proof.**

**Second: #2, `count_writable_pages`** (2–3 days more; 2.6× together). It was already planned.

**Third: #3, precomputed G2 line tables** (1½–2½ days). This makes ticket blocks cheap.

**Leave for later:** projective pairing coordinates and parallelism.
