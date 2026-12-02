# Mutation triage, 2026-12

Every mutant that survived a full `cargo mutants` run of the workspace (2026-12-01/02), and what
became of it. The run is in four parts, all at `main` 252119d's Rust (the branches add only
workflow changes):

- [46721530981](https://github.com/ascrivener/jam-rs-verified/actions/runs/46721530981): the
  workflow of #218, without the memory cap. Its 19 shards that finished are used; it was then
  cancelled.
- [46740664350](https://github.com/ascrivener/jam-rs-verified/actions/runs/46740664350) (4 shards)
  and [46744677290](https://github.com/ascrivener/jam-rs-verified/actions/runs/46744677290) (75
  shards): the remaining shards, with the memory cap.
- [46766287322](https://github.com/ascrivener/jam-rs-verified/actions/runs/46766287322): the three
  recompiler crates again, on arm64 (#227). Their x86_64 results are not used.

Counts and missed lists come from the job logs. The uploaded `mutants.out` of 13 shards (6 of
jam-hash, 7 of jam-pvm) holds fewer outcomes than the shard tested; the cause is not established.
Every job log ends with the shard's full summary and lists each missed mutant. The counts add up to
the 10,262 mutants the plan listed.

## How the run was made

- **Workflow** (`.github/workflows/mutants.yml`, #218): for each crate, cargo-mutants 27.1.0 runs
  the tests of the crate and of every workspace crate that depends on it. These are the only tests
  that can observe one of its mutants. Tests run under nextest in the `mutants` profile (opt-level
  1, overflow checks and debug assertions on), with a 120s test timeout and shards of 120 mutants.
  The recompiler crates ran on arm64 (#227), the rest on x86_64.
- **Doctests are not run** (nextest skips them). That loses nothing here: the workspace has no
  doctests. `cargo test --doc --workspace` runs 0 tests in every crate, and no doc comment holds a
  code block.
- **Memory.** A `+= 1` → `*= 1` mutant of a loop counter loops forever while pushing to a vector. On
  2026-12-01 such mutants exhausted the runner's memory and took about half the shards down with
  them. Test binaries now run with RLIMIT_DATA at 6 GiB (`scripts/mutants-runner.sh`), inside a
  cgroup with `MemoryMax=13G`, so such a mutant fails its own test.
- **The earlier run is void.** In run 46683063554 (main, 2026-12-01) almost every mutant timed out:
  cargo-mutants set a 20s timeout from a baseline that tests only the mutated crate, but each mutant
  then ran the whole workspace suite (about 8 minutes in debug). Its failed jobs lost their runners.
  Neither it nor the 2026-11-30 run is used here.

## Outcomes

Each missed mutant gets one of these outcomes:

- **T** (test added): a Rust test now fails on the mutant. Checked by re-running `cargo mutants` on
  the function after the test was added.
- **E** (equivalent): the mutant cannot change any result. The reason is given.
- **P** (proof only): no practical Rust test, but a refinement theorem rules the mutant out. The
  theorem is named.
- **A** (for Adam): neither a test nor a theorem catches it, and it isn't equivalent. These are
  listed under "Needs a decision".

A survivor in an extracted crate is, in principle, also caught by its refinement theorem: the
mutated Rust would give different Generated Lean, and the proof would no longer go through.
That holds only for inputs inside the theorem's hypotheses (`CtxInv`, `BalanceBound`, …). So this
triage adds a Rust test wherever one is cheap, and it reads the theorem statement only where a test
is impractical.

## Findings

1. **No survivor shows a refinement theorem that fails to constrain what it should.** Every
   survivor that no test now catches is either equivalent (E) or inside a function whose theorem
   determines its output (P). Each P theorem is a full functional statement: it equates the
   function with jam-lean's definition or with an explicit value, or, for the recompiler, it is
   lean-isa's template and placement correctness. P is read from the statements; no mutant was
   re-extracted and re-proved.
2. **One item for Adam (A): `jam-recomp-native`'s `exit_addr()` is checked by nothing.** It has 4
   mutants: `→ 0`, `→ 1`, `+ → -`, `+ → *`. Native code returns through X24, which the trampoline
   sets itself (`tramp_enter` proves X24 = entry + `EXIT_OFFSET`). `exit_addr()` only feeds
   `place_code`'s check that the exit lies outside the code. A wrong value changes no result, but the
   proved model's `Layout.exitAddr` would then differ from the real return address. The crate is
   trusted and proved at binary level, and was out of this session's scope. Options:
   - (a) a test in `crates/jam-recomp-native/tests` that X24 at an exit stub equals `exit_addr()`;
   - (b) derive the exit address from the trampoline's own symbol in one place, used by both;
   - (c) record it under the trusted base, unchanged.

   Recommendation: (a), alongside the trust-analysis fixes.
3. **The block-import and accumulation pipeline are checked by proofs only.** The P survivors are
   almost all in `jam-block/src/import.rs` (the stages of Υ), `jam-block/src/serialize.rs` and
   `jam-block/src/encode.rs` (state and extrinsic encodings), and `jam-accumulate`'s `psi_a.rs`,
   `seq.rs`, `delta.rs`, `outer.rs` and `stf.rs`. They include whole-function mutants such as
   `header_stage -> Ok(())` and `extrinsic_hash -> Default::default()`. Rust tests don't reach
   these paths: the v0.8.1 trace vectors that would (`jam-vectors/tests/traces.rs`) are `#[ignore]`d,
   because their pin is an open decision. The proofs `import_block_spec_*` and `psi_a_spec` and the
   per-stage `_spec` theorems still rule every one of these mutants out. Pinning the traces would
   give the pipeline test coverage independent of the proofs; that decision is Adam's.
4. **Gaps the tests had, now closed (T).** Recurring patterns:
   - **Service ids at 2^32.** Every host call that reads a service id (`transfer`, `eject`, `query`,
     `solicit`, `forget`, `provide`, `new`, `supervisor`, `upgrade`, `write`, `assign`, and
     `named_account`) was tested above 2^32 only with `1 << 40`. Its low 32 bits name no service, so
     a mutant that dropped the bound or moved it by one went unnoticed. The new tests use
     `2^32 + d`, whose low bits name an existing service, and the id 2^32 − 1 itself.
   - **Boundaries met exactly**: `charge`, `add_gas`, `mul_gas`, `range_ok` at 2^32, `write_value`'s
     clamps, `fixed_at`, the deposit footprints, CASH and `new`'s payment at equality, the memo-gas
     bound, and the transfer/new/assign mode 3.
   - **Constants and tables**: the host-call result codes, `fetch_gas`'s 16 cases,
     `REQUEST_LEN_BOUND`, and heap bounds (Z_I).
   - **Hashes**: Keccak/SHA3 had no message of 136 octets or more, so its full-block path was
     untested. The new vectors come from Python's `hashlib`. SHA-512 now has a message whose padding
     ends just before the length field, and the `Keccak256` trait instance has its own test.
   - **Crypto rejections**: a G1 point outside the subgroup; non-canonical coordinates for G1 and
     for G2's x.c0; the tower's equalities on elements that differ in one component; and an `Fq`
     inverse whose Euclid run needs 413 steps, which a fuel of ⌊log2 p⌋ + 6 would not cover.
   - **PVM**: a table of every branch condition, unsigned and signed.
   - **Rounding**: the dispute verdict's ⌊2k/3⌋ + 1 and assurances' ⌊2v/3⌋ for k, v not divisible
     by 3. The vectors use 6 and 1023, where the rounding term vanishes.
5. **The recompiler needs arm64 (#227).** On x86_64, `jam-recomp-native`'s code and the native
   tests are compiled out, so 18 of its 28 mutants survived there. The native tests also never checked
   `jam-recomp-arm64`'s templates. On arm64 the recompiler's survivors fall from 281 to 185:
   - 124 E: 123 are `|` → `^` in the encoder, and 1 is a dropped `munmap`;
   - 54 P: 50 are covered by lean-isa's template and compile proofs, among them all 29
     two-register-immediate `imm_map` arms (the native tests run none of those rows), and 4 by the
     recomp-rt specs;
   - 3 T: short-branch helpers with no caller, now tested;
   - 4 A: `exit_addr` (item 2).
6. **The workflow measured nothing before #218.** See "How the run was made". The scheduled
   nightly on `main` still ran the old workflow on 2026-12-01 (46745908187); its results are
   meaningless.

<!-- COUNTS -->
## Counts

| crate | mutants | caught | timeout | unviable | missed | T | E | P | A |
|---|---|---|---|---|---|---|---|---|---|
| jam-account | 181 | 150 | 2 | 18 | 11 | 8 | 3 | 0 | 0 |
| jam-accumulate | 1743 | 866 | 56 | 228 | 593 | 139 | 3 | 451 | 0 |
| jam-assurances | 98 | 85 | 5 | 5 | 3 | 2 | 1 | 0 | 0 |
| jam-authorization | 63 | 60 | 2 | 0 | 1 | 0 | 1 | 0 | 0 |
| jam-bandersnatch | 215 | 156 | 9 | 20 | 30 | 3 | 21 | 6 | 0 |
| jam-block | 407 | 197 | 9 | 29 | 172 | 4 | 1 | 167 | 0 |
| jam-bls12381 | 330 | 220 | 15 | 52 | 43 | 12 | 29 | 2 | 0 |
| jam-codec | 544 | 453 | 9 | 70 | 12 | 7 | 5 | 0 | 0 |
| jam-collections | 194 | 151 | 11 | 30 | 2 | 1 | 1 | 0 | 0 |
| jam-crypto-field | 390 | 329 | 17 | 29 | 15 | 4 | 9 | 2 | 0 |
| jam-disputes | 270 | 225 | 17 | 14 | 14 | 4 | 0 | 10 | 0 |
| jam-ed25519 | 101 | 80 | 4 | 14 | 3 | 3 | 0 | 0 | 0 |
| jam-hash | 722 | 623 | 30 | 4 | 65 | 22 | 43 | 0 | 0 |
| jam-history | 140 | 120 | 2 | 5 | 13 | 1 | 12 | 0 | 0 |
| jam-preimages | 75 | 67 | 4 | 1 | 3 | 3 | 0 | 0 | 0 |
| jam-pvm | 1958 | 1737 | 35 | 123 | 63 | 23 | 20 | 20 | 0 |
| jam-recomp-arm64 | 1038 | 779 | 5 | 78 | 176 | 3 | 123 | 50 | 0 |
| jam-recomp-native | 28 | 23 | 0 | 0 | 5 | 0 | 1 | 0 | 4 |
| jam-recomp-rt | 166 | 129 | 2 | 31 | 4 | 0 | 0 | 4 | 0 |
| jam-reports | 356 | 297 | 19 | 11 | 29 | 0 | 0 | 29 | 0 |
| jam-ring | 548 | 425 | 19 | 47 | 57 | 4 | 9 | 44 | 0 |
| jam-safrole | 290 | 260 | 13 | 10 | 7 | 0 | 5 | 2 | 0 |
| jam-shuffle | 69 | 60 | 1 | 2 | 6 | 0 | 6 | 0 | 0 |
| jam-statistics | 214 | 184 | 15 | 15 | 0 | 0 | 0 | 0 | 0 |
| jam-trie | 113 | 102 | 8 | 2 | 1 | 0 | 1 | 0 | 0 |
| jam-work | 9 | 8 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| **all** | **10262** | **7786** | **309** | **839** | **1328** | **243** | **294** | **787** | **4** |
<!-- /COUNTS -->

<!-- TABLES -->
## Every missed mutant

### jam-account

| mutant | outcome |
|---|---|
| `lib.rs:32:30: replace < with <= in <impl Key for Key27>::key_cmp` | E: the comparison runs only where the octets differ, where < and <= agree |
| `lib.rs:53:49: replace - with /` | T |
| `lib.rs:208:17: replace > with >= in write_footprint` | E: at klen = 2^64 - 35, 34 + klen = 2^64 - 1 leaves no room for a non-empty value (an empty one returns before this check), so both give None |
| `lib.rs:208:28: replace - with / in write_footprint` | T |
| `lib.rs:212:17: replace > with >= in write_footprint` | T |
| `lib.rs:212:28: replace - with / in write_footprint` | T |
| `lib.rs:230:14: replace > with >= in request_footprint` | T |
| `lib.rs:230:25: replace - with / in request_footprint` | T |
| `lib.rs:248:10: replace > with >= in threshold` | E: s = g gives 0 either way |
| `lib.rs:274:25: replace < with <= in available_at` | T |
| `lib.rs:392:57: replace + with * in ServiceAccount::request_erase` | T |

### jam-accumulate

| mutant | outcome |
|---|---|
| `delta.rs:41:13: replace < with > in services` | P: services_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:43:11: replace += with *= in services` | P: services_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:43:11: replace += with -= in services` | P: services_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:46:14: replace < with > in services` | P: services_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:48:12: replace += with *= in services` | P: services_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:48:12: replace += with -= in services` | P: services_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:59:13: replace < with == in needed` | P: needed_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:59:13: replace < with > in needed` | P: needed_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:66:13: replace < with > in needed` | P: needed_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:68:11: replace += with *= in needed` | P: needed_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:68:11: replace += with -= in needed` | P: needed_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:74:13: replace < with == in needed` | P: needed_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:74:13: replace < with > in needed` | P: needed_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:99:5: replace run_needed -> Vec<Outcome> with vec![]` | P: run_needed_loop_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:101:13: replace < with == in run_needed` | P: run_needed_loop_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:101:13: replace < with > in run_needed` | P: run_needed_loop_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:111:5: replace find_out -> Option<&AccOut> with None` | P: find_out_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:112:13: replace < with <= in find_out` | P: find_out_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:112:13: replace < with == in find_out` | P: find_out_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:112:13: replace < with > in find_out` | P: find_out_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:113:25: replace == with != in find_out` | P: find_out_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:149:5: replace discards -> bool with false` | P: discards_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:149:5: replace discards -> bool with true` | P: discards_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:167:5: replace acc_outcomes -> Vec<Outcome> with vec![]` | P: acc_outcomes_loop_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:169:13: replace < with == in acc_outcomes` | P: acc_outcomes_loop_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:169:13: replace < with > in acc_outcomes` | P: acc_outcomes_loop_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:180:5: replace acc_ref -> Option<&AccOut> with None` | P: acc_ref_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:185:5: replace gas_of -> u64 with 0` | P: gas_of_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:193:5: replace gas_list -> Vec<(u32, u64)> with vec![(0, 0)]` | P: gas_list_loop_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:193:5: replace gas_list -> Vec<(u32, u64)> with vec![(1, 0)]` | P: gas_list_loop_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:205:5: replace yield_of -> Option<[u8; 32]> with None` | P: yield_of_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:205:5: replace yield_of -> Option<[u8; 32]> with Some([0; 32])` | P: yield_of_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:205:5: replace yield_of -> Option<[u8; 32]> with Some([1; 32])` | P: yield_of_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:213:5: replace yields -> Vec<(u32, [u8; 32])> with vec![(0, [0; 32])]` | P: yields_loop_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:213:5: replace yields -> Vec<(u32, [u8; 32])> with vec![(0, [1; 32])]` | P: yields_loop_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:213:5: replace yields -> Vec<(u32, [u8; 32])> with vec![(1, [0; 32])]` | P: yields_loop_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:213:5: replace yields -> Vec<(u32, [u8; 32])> with vec![(1, [1; 32])]` | P: yields_loop_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:213:5: replace yields -> Vec<(u32, [u8; 32])> with vec![]` | P: yields_loop_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:215:13: replace < with == in yields` | P: yields_loop_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:215:13: replace < with > in yields` | P: yields_loop_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:227:5: replace xfers_of -> Vec<DeferredTransfer> with vec![]` | P: xfers_of_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:235:5: replace append_xfers -> Vec<DeferredTransfer> with vec![]` | P: append_xfers_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `delta.rs:237:13: replace < with > in append_xfers` | P: append_xfers_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `delta.rs:239:11: replace += with *= in append_xfers` | P: append_xfers_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `delta.rs:239:11: replace += with -= in append_xfers` | P: append_xfers_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `delta.rs:246:5: replace xfers_out -> Vec<DeferredTransfer> with vec![]` | P: xfers_out_loop_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:248:13: replace < with == in xfers_out` | P: xfers_out_loop_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:248:13: replace < with > in xfers_out` | P: xfers_out_loop_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:258:5: replace get_account -> Option<jam_account::ServiceAccount> with None` | P: get_account_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:266:5: replace account_in -> Option<jam_account::ServiceAccount> with None` | P: account_in_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:274:5: replace modified_in -> bool with false` | P: modified_in_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:274:5: replace modified_in -> bool with true` | P: modified_in_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:283:5: replace m_of -> Option<jam_account::ServiceAccount> with None` | P: m_of_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:295:13: replace < with > in m_map` | P: m_map_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:300:11: replace += with *= in m_map` | P: m_map_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:300:11: replace += with -= in m_map` | P: m_map_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:317:13: replace < with == in new_accounts` | P: new_accounts_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:317:13: replace < with > in new_accounts` | P: new_accounts_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:333:13: replace < with > in merge_new` | P: merge_new_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:335:11: replace += with *= in merge_new` | P: merge_new_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:335:11: replace += with -= in merge_new` | P: merge_new_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:342:5: replace assigner_in -> u32 with 0` | P: assigner_in_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:342:5: replace assigner_in -> u32 with 1` | P: assigner_in_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:350:5: replace queue_at -> Vec<[u8; 32]> with vec![[0; 32]]` | P: queue_at_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:350:5: replace queue_at -> Vec<[u8; 32]> with vec![[1; 32]]` | P: queue_at_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:350:5: replace queue_at -> Vec<[u8; 32]> with vec![]` | P: queue_at_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:350:10: replace < with <= in queue_at` | P: queue_at_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:350:10: replace < with == in queue_at` | P: queue_at_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:350:10: replace < with > in queue_at` | P: queue_at_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:359:5: replace queue_in -> Vec<[u8; 32]> with vec![[0; 32]]` | P: queue_in_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:359:5: replace queue_in -> Vec<[u8; 32]> with vec![[1; 32]]` | P: queue_in_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:359:5: replace queue_in -> Vec<[u8; 32]> with vec![]` | P: queue_in_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:367:5: replace staging_in -> Vec<[u8; 336]> with vec![[0; 336]]` | P: staging_in_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:367:5: replace staging_in -> Vec<[u8; 336]> with vec![[1; 336]]` | P: staging_in_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:367:5: replace staging_in -> Vec<[u8; 336]> with vec![]` | P: staging_in_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:375:5: replace privileges_in -> (u32, u32, u32) with (0, 0, 0)` | P: privileges_in_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:375:5: replace privileges_in -> (u32, u32, u32) with (0, 0, 1)` | P: privileges_in_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:375:5: replace privileges_in -> (u32, u32, u32) with (0, 1, 0)` | P: privileges_in_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:375:5: replace privileges_in -> (u32, u32, u32) with (0, 1, 1)` | P: privileges_in_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:375:5: replace privileges_in -> (u32, u32, u32) with (1, 0, 0)` | P: privileges_in_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:375:5: replace privileges_in -> (u32, u32, u32) with (1, 0, 1)` | P: privileges_in_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:375:5: replace privileges_in -> (u32, u32, u32) with (1, 1, 0)` | P: privileges_in_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:375:5: replace privileges_in -> (u32, u32, u32) with (1, 1, 1)` | P: privileges_in_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:394:13: replace < with > in privileged_state` | P: privileged_state_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:403:14: replace < with <= in privileged_state` | P: privileged_state_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:403:14: replace < with == in privileged_state` | P: privileged_state_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:403:14: replace < with > in privileged_state` | P: privileged_state_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:406:12: replace += with *= in privileged_state` | P: privileged_state_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:406:12: replace += with -= in privileged_state` | P: privileged_state_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:425:5: replace prov_insert_one -> Vec<Provision> with vec![]` | P: prov_insert_one_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:427:8: delete ! in prov_insert_one` | P: prov_insert_one_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:429:14: replace == with != in prov_insert_one` | P: prov_insert_one_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:440:5: replace prov_union -> Vec<Provision> with vec![]` | P: prov_union_loop_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:442:13: replace < with > in prov_union` | P: prov_union_loop_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:444:11: replace += with *= in prov_union` | P: prov_union_loop_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:444:11: replace += with -= in prov_union` | P: prov_union_loop_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:451:5: replace provisions_of -> Vec<Provision> with vec![]` | P: provisions_of_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:459:5: replace provisions_union -> Vec<Provision> with vec![]` | P: provisions_union_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:461:13: replace < with == in provisions_union` | P: provisions_union_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `delta.rs:461:13: replace < with > in provisions_union` | P: provisions_union_spec (lean/Refines/JamAccumulate/Delta.lean) |
| `handler.rs:46:14: replace == with != in general_on_self` | P: general_on_self_spec (lean/Refines/JamAccumulate/Handler.lean) |
| `handler.rs:48:21: replace == with != in general_on_self` | P: general_on_self_spec (lean/Refines/JamAccumulate/Handler.lean) |
| `handler.rs:58:12: replace < with <= in host_unknown` | P: host_unknown_spec (lean/Refines/JamAccumulate/Handler.lean) |
| `handler.rs:58:12: replace < with == in host_unknown` | P: host_unknown_spec (lean/Refines/JamAccumulate/Handler.lean) |
| `handler.rs:58:12: replace < with > in host_unknown` | P: host_unknown_spec (lean/Refines/JamAccumulate/Handler.lean) |
| `handler.rs:61:32: replace - with + in host_unknown` | P: host_unknown_spec (lean/Refines/JamAccumulate/Handler.lean) |
| `handler.rs:61:32: replace - with / in host_unknown` | P: host_unknown_spec (lean/Refines/JamAccumulate/Handler.lean) |
| `handler.rs:67:10: replace == with != in dispatch` | P: dispatch_spec (lean/Refines/JamAccumulate/Handler.lean) |
| `handler.rs:69:17: replace == with != in dispatch` | P: dispatch_spec (lean/Refines/JamAccumulate/Handler.lean) |
| `handler.rs:71:17: replace == with != in dispatch` | P: dispatch_spec (lean/Refines/JamAccumulate/Handler.lean) |
| `handler.rs:73:17: replace == with != in dispatch` | P: dispatch_spec (lean/Refines/JamAccumulate/Handler.lean) |
| `handler.rs:73:22: replace \|\| with && in dispatch` | P: dispatch_spec (lean/Refines/JamAccumulate/Handler.lean) |
| `handler.rs:73:27: replace == with != in dispatch` | P: dispatch_spec (lean/Refines/JamAccumulate/Handler.lean) |
| `handler.rs:73:32: replace \|\| with && in dispatch` | P: dispatch_spec (lean/Refines/JamAccumulate/Handler.lean) |
| `handler.rs:73:37: replace == with != in dispatch` | P: dispatch_spec (lean/Refines/JamAccumulate/Handler.lean) |
| `handler.rs:75:17: replace == with != in dispatch` | P: dispatch_spec (lean/Refines/JamAccumulate/Handler.lean) |
| `handler.rs:77:17: replace == with != in dispatch` | P: dispatch_spec (lean/Refines/JamAccumulate/Handler.lean) |
| `handler.rs:79:17: replace == with != in dispatch` | P: dispatch_spec (lean/Refines/JamAccumulate/Handler.lean) |
| `handler.rs:81:17: replace == with != in dispatch` | P: dispatch_spec (lean/Refines/JamAccumulate/Handler.lean) |
| `handler.rs:83:17: replace == with != in dispatch` | P: dispatch_spec (lean/Refines/JamAccumulate/Handler.lean) |
| `handler.rs:85:17: replace == with != in dispatch` | P: dispatch_spec (lean/Refines/JamAccumulate/Handler.lean) |
| `handler.rs:87:17: replace == with != in dispatch` | P: dispatch_spec (lean/Refines/JamAccumulate/Handler.lean) |
| `handler.rs:89:17: replace == with != in dispatch` | P: dispatch_spec (lean/Refines/JamAccumulate/Handler.lean) |
| `handler.rs:91:17: replace == with != in dispatch` | P: dispatch_spec (lean/Refines/JamAccumulate/Handler.lean) |
| `handler.rs:93:17: replace == with != in dispatch` | P: dispatch_spec (lean/Refines/JamAccumulate/Handler.lean) |
| `handler.rs:95:17: replace == with != in dispatch` | P: dispatch_spec (lean/Refines/JamAccumulate/Handler.lean) |
| `handler.rs:97:17: replace == with != in dispatch` | P: dispatch_spec (lean/Refines/JamAccumulate/Handler.lean) |
| `handler.rs:99:17: replace == with != in dispatch` | P: dispatch_spec (lean/Refines/JamAccumulate/Handler.lean) |
| `handler.rs:101:17: replace == with != in dispatch` | P: dispatch_spec (lean/Refines/JamAccumulate/Handler.lean) |
| `handler.rs:103:17: replace == with != in dispatch` | P: dispatch_spec (lean/Refines/JamAccumulate/Handler.lean) |
| `host/accumulate.rs:66:18: replace > with == in host_write` | T |
| `host/accumulate.rs:66:18: replace > with >= in host_write` | T |
| `host/accumulate.rs:149:20: replace > with >= in mul_gas` | T |
| `host/accumulate.rs:167:5: replace maps_equal -> bool with true` | T |
| `host/accumulate.rs:170:19: replace < with == in maps_equal` | T |
| `host/accumulate.rs:170:19: replace < with > in maps_equal` | T |
| `host/accumulate.rs:171:33: replace \|\| with && in maps_equal` | T |
| `host/accumulate.rs:181:5: replace assigners_ok -> bool with true` | T |
| `host/accumulate.rs:183:21: replace < with <= in assigners_ok` | T |
| `host/accumulate.rs:183:21: replace < with == in assigners_ok` | T |
| `host/accumulate.rs:183:21: replace < with > in assigners_ok` | T |
| `host/accumulate.rs:185:45: replace != with == in assigners_ok` | T |
| `host/accumulate.rs:274:11: replace != with == in bless_allowed` | T |
| `host/accumulate.rs:310:11: replace > with >= in not_service_ids` | T |
| `host/accumulate.rs:313:11: replace > with == in not_service_ids` | T |
| `host/accumulate.rs:313:11: replace > with >= in not_service_ids` | T |
| `host/accumulate.rs:316:11: replace > with == in not_service_ids` | T |
| `host/accumulate.rs:316:11: replace > with >= in not_service_ids` | T |
| `host/accumulate.rs:400:29: replace > with >= in host_assign` | T |
| `host/accumulate.rs:420:26: replace / with * in valid_key_count` | T |
| `host/accumulate.rs:431:27: replace * with + in chunks336` | T |
| `host/accumulate.rs:494:32: replace > with == in host_upgrade` | T |
| `host/accumulate.rs:494:32: replace > with >= in host_upgrade` | T |
| `host/accumulate.rs:532:28: replace > with == in host_supervisor` | T |
| `host/accumulate.rs:532:28: replace > with >= in host_supervisor` | T |
| `host/accumulate.rs:532:46: replace \|\| with && in host_supervisor` | T |
| `host/accumulate.rs:532:51: replace > with == in host_supervisor` | T |
| `host/accumulate.rs:532:51: replace > with >= in host_supervisor` | T |
| `host/accumulate.rs:577:68: replace - with + in check_id` | T |
| `host/accumulate.rs:577:68: replace - with / in check_id` | T |
| `host/accumulate.rs:577:76: replace << with >> in check_id` | T |
| `host/accumulate.rs:577:82: replace - with + in check_id` | T |
| `host/accumulate.rs:577:82: replace - with / in check_id` | T |
| `host/accumulate.rs:588:10: replace > with == in id_taken` | T |
| `host/accumulate.rs:588:10: replace > with >= in id_taken` | T |
| `host/accumulate.rs:612:5: replace self_created -> u32 with 0` | T |
| `host/accumulate.rs:612:5: replace self_created -> u32 with 1` | T |
| `host/accumulate.rs:630:13: replace > with >= in new_refused` | T |
| `host/accumulate.rs:668:15: replace < with <= in new_pay` | T |
| `host/accumulate.rs:673:16: replace < with <= in new_pay` | T |
| `host/accumulate.rs:673:16: replace < with == in new_pay` | T |
| `host/accumulate.rs:676:18: replace - with + in new_pay` | T |
| `host/accumulate.rs:676:18: replace - with / in new_pay` | T |
| `host/accumulate.rs:678:37: replace < with <= in new_pay` | T |
| `host/accumulate.rs:678:37: replace < with == in new_pay` | T |
| `host/accumulate.rs:687:11: replace < with <= in new_reg_pick` | T |
| `host/accumulate.rs:708:13: replace + with * in new_ids` | T |
| `host/accumulate.rs:708:13: replace + with - in new_ids` | T |
| `host/accumulate.rs:708:64: replace + with * in new_ids` | T |
| `host/accumulate.rs:708:64: replace + with - in new_ids` | T |
| `host/accumulate.rs:708:70: replace % with + in new_ids` | T |
| `host/accumulate.rs:708:70: replace % with / in new_ids` | T |
| `host/accumulate.rs:708:86: replace - with + in new_ids` | T |
| `host/accumulate.rs:708:86: replace - with / in new_ids` | T |
| `host/accumulate.rs:708:99: replace - with + in new_ids` | T |
| `host/accumulate.rs:708:99: replace - with / in new_ids` | T |
| `host/accumulate.rs:708:107: replace << with >> in new_ids` | T |
| `host/accumulate.rs:709:47: replace + with * in new_ids` | T |
| `host/accumulate.rs:709:47: replace + with - in new_ids` | T |
| `host/accumulate.rs:724:10: replace > with == in new_checked` | T |
| `host/accumulate.rs:724:10: replace > with >= in new_checked` | T |
| `host/accumulate.rs:812:28: replace > with == in host_eject` | T |
| `host/accumulate.rs:812:28: replace > with >= in host_eject` | T |
| `host/accumulate.rs:876:19: replace > with >= in transfer_cash` | T |
| `host/accumulate.rs:881:19: replace > with >= in transfer_cash` | T |
| `host/accumulate.rs:884:18: replace - with + in transfer_cash` | T |
| `host/accumulate.rs:884:18: replace - with / in transfer_cash` | T |
| `host/accumulate.rs:895:17: replace + with - in transfer_cash` | T |
| `host/accumulate.rs:902:12: replace > with == in transfer_check` | T |
| `host/accumulate.rs:902:12: replace > with >= in transfer_check` | T |
| `host/accumulate.rs:902:30: replace \|\| with && in transfer_check` | T |
| `host/accumulate.rs:902:37: replace > with == in transfer_check` | T |
| `host/accumulate.rs:902:37: replace > with >= in transfer_check` | T |
| `host/accumulate.rs:914:13: replace > with >= in transfer_check` | T |
| `host/accumulate.rs:917:27: replace < with <= in transfer_check` | T |
| `host/accumulate.rs:921:25: replace == with != in transfer_check` | T |
| `host/accumulate.rs:1030:33: replace > with == in host_query` | T |
| `host/accumulate.rs:1030:33: replace > with >= in host_query` | T |
| `host/accumulate.rs:1119:28: replace > with == in host_solicit` | T |
| `host/accumulate.rs:1119:28: replace > with >= in host_solicit` | T |
| `host/accumulate.rs:1219:28: replace > with == in host_forget` | T |
| `host/accumulate.rs:1219:28: replace > with >= in host_forget` | T |
| `host/accumulate.rs:1262:18: replace < with <= in prov_lt` | E: the comparison runs only where the operands differ (or picks the shorter of two equal lengths), where < and <= agree |
| `host/accumulate.rs:1264:24: replace < with <= in prov_lt` | E: the comparison runs only where the operands differ (or picks the shorter of two equal lengths), where < and <= agree |
| `host/accumulate.rs:1268:25: replace < with <= in prov_lt` | E: the comparison runs only where the operands differ (or picks the shorter of two equal lengths), where < and <= agree |
| `host/accumulate.rs:1310:28: replace > with == in host_provide` | T |
| `host/accumulate.rs:1310:28: replace > with >= in host_provide` | T |
| `host/general.rs:21:32: replace - with /` | T |
| `host/general.rs:23:31: replace - with /` | T |
| `host/general.rs:25:31: replace - with /` | T |
| `host/general.rs:27:32: replace - with /` | T |
| `host/general.rs:29:32: replace - with /` | T |
| `host/general.rs:31:32: replace - with /` | T |
| `host/general.rs:33:31: replace - with /` | T |
| `host/general.rs:35:31: replace - with /` | T |
| `host/general.rs:44:22: replace << with >>` | T |
| `host/general.rs:68:18: replace > with == in add_gas` | T |
| `host/general.rs:68:18: replace > with >= in add_gas` | T |
| `host/general.rs:83:20: replace < with <= in charge` | T |
| `host/general.rs:97:10: replace > with == in range_ok` | T |
| `host/general.rs:97:10: replace > with >= in range_ok` | T |
| `host/general.rs:97:25: replace \|\| with && in range_ok` | T |
| `host/general.rs:97:30: replace > with == in range_ok` | T |
| `host/general.rs:97:30: replace > with >= in range_ok` | T |
| `host/general.rs:97:45: replace - with + in range_ok` | T |
| `host/general.rs:97:45: replace - with / in range_ok` | T |
| `host/general.rs:101:23: replace - with + in range_ok` | T |
| `host/general.rs:101:23: replace - with / in range_ok` | T |
| `host/general.rs:136:10: replace > with >= in read_mem` | T |
| `host/general.rs:161:19: replace < with <= in write_value` | T |
| `host/general.rs:162:18: replace < with <= in write_value` | T |
| `host/general.rs:162:18: replace < with == in write_value` | T |
| `host/general.rs:172:18: replace > with >= in write_value` | T |
| `host/general.rs:195:5: replace round_zone -> u64 with 0` | T |
| `host/general.rs:195:5: replace round_zone -> u64 with 1` | T |
| `host/general.rs:206:23: replace + with - in heap_bounds` | T |
| `host/general.rs:207:28: replace - with + in heap_bounds` | T |
| `host/general.rs:207:32: replace * with + in heap_bounds` | T |
| `host/general.rs:207:32: replace * with / in heap_bounds` | T |
| `host/general.rs:207:39: replace - with / in heap_bounds` | T |
| `host/general.rs:218:13: replace < with <= in count_writable` | T |
| `host/general.rs:233:18: replace < with <= in host_grow_heap` | T |
| `host/general.rs:236:29: replace > with >= in host_grow_heap` | T |
| `host/general.rs:260:9: delete match arm 3 in fetch_gas` | T |
| `host/general.rs:261:9: delete match arm 4 in fetch_gas` | T |
| `host/general.rs:262:9: delete match arm 5 in fetch_gas` | T |
| `host/general.rs:263:9: delete match arm 6 in fetch_gas` | T |
| `host/general.rs:264:9: delete match arm 7 in fetch_gas` | T |
| `host/general.rs:265:9: delete match arm 8 in fetch_gas` | T |
| `host/general.rs:266:9: delete match arm 9 in fetch_gas` | T |
| `host/general.rs:267:9: delete match arm 10 in fetch_gas` | T |
| `host/general.rs:268:9: delete match arm 11 in fetch_gas` | T |
| `host/general.rs:269:9: delete match arm 12 in fetch_gas` | T |
| `host/general.rs:270:9: delete match arm 13 in fetch_gas` | T |
| `host/general.rs:271:9: delete match arm 14 in fetch_gas` | T |
| `host/general.rs:272:9: delete match arm 15 in fetch_gas` | T |
| `host/general.rs:293:17: replace == with != in fetch_value` | T |
| `host/general.rs:294:14: replace < with <= in fetch_value` | T |
| `host/general.rs:294:14: replace < with == in fetch_value` | T |
| `host/general.rs:294:14: replace < with > in fetch_value` | T |
| `host/general.rs:337:17: replace > with == in named_account` | T |
| `host/general.rs:337:17: replace > with >= in named_account` | T |
| `outer.rs:26:5: replace has -> bool with false` | P: has_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:26:5: replace has -> bool with true` | P: has_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:27:13: replace < with <= in has` | P: has_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:27:13: replace < with == in has` | P: has_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:27:13: replace < with > in has` | P: has_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:28:17: replace == with != in has` | P: has_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:31:11: replace += with *= in has` | P: has_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:31:11: replace += with -= in has` | P: has_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:38:5: replace supervises_one -> bool with false` | P: supervises_one_loop_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:38:5: replace supervises_one -> bool with true` | P: supervises_one_loop_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:39:13: replace < with <= in supervises_one` | P: supervises_one_loop_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:39:13: replace < with == in supervises_one` | P: supervises_one_loop_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:39:13: replace < with > in supervises_one` | P: supervises_one_loop_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:40:17: replace != with == in supervises_one` | P: supervises_one_loop_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:40:25: replace && with \|\| in supervises_one` | P: supervises_one_loop_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:40:58: replace == with != in supervises_one` | P: supervises_one_loop_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:43:11: replace += with *= in supervises_one` | P: supervises_one_loop_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:43:11: replace += with -= in supervises_one` | P: supervises_one_loop_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:52:5: replace waits -> bool with false` | P: waits_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:52:5: replace waits -> bool with true` | P: waits_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:53:31: replace && with \|\| in waits` | P: waits_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:53:45: replace \|\| with && in waits` | P: waits_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:53:59: replace && with \|\| in waits` | P: waits_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:53:64: replace != with == in waits` | P: waits_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:54:7: replace \|\| with && in waits` | P: waits_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:66:5: replace partition_xfers -> (Vec<DeferredTransfer>, Vec<DeferredTransfer>) with (vec![], vec![])` | P: partition_xfers_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:70:13: replace < with > in partition_xfers` | P: partition_xfers_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:73:12: delete ! in partition_xfers` | P: partition_xfers_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:73:15: replace && with \|\| in partition_xfers` | P: partition_xfers_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:81:11: replace += with *= in partition_xfers` | P: partition_xfers_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:81:11: replace += with -= in partition_xfers` | P: partition_xfers_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:112:5: replace pick -> u32 with 0` | P: pick_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:112:5: replace pick -> u32 with 1` | P: pick_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:112:10: replace == with != in pick` | P: pick_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:123:5: replace discarded -> bool with false` | P: discarded_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:123:5: replace discarded -> bool with true` | P: discarded_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:123:30: replace && with \|\| in discarded` | P: discarded_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:123:35: replace != with == in discarded` | P: discarded_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:123:40: replace && with \|\| in discarded` | P: discarded_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:130:5: replace provided -> Option<ServiceAccount> with None` | P: provided_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:152:5: replace provided_in -> Option<ServiceAccount> with None` | P: provided_in_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:166:13: replace < with > in integrate_provisions` | P: integrate_provisions_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:172:11: replace += with *= in integrate_provisions` | P: integrate_provisions_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `outer.rs:172:11: replace += with -= in integrate_provisions` | P: integrate_provisions_spec (lean/Refines/JamAccumulate/Outer.lean) |
| `psi_a.rs:75:33: replace % with + in init_implications` | P: init_implications_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:75:33: replace % with / in init_implications` | P: init_implications_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:75:47: replace - with + in init_implications` | P: init_implications_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:75:47: replace - with / in init_implications` | P: init_implications_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:75:55: replace - with + in init_implications` | P: init_implications_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:75:55: replace - with / in init_implications` | P: init_implications_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:75:62: replace + with * in init_implications` | P: init_implications_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:75:62: replace + with - in init_implications` | P: init_implications_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:76:40: replace + with * in init_implications` | P: init_implications_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:76:40: replace + with - in init_implications` | P: init_implications_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:91:5: replace bal_amount -> u64 with 0` | P: bal_amount_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:91:5: replace bal_amount -> u64 with 1` | P: bal_amount_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:105:5: replace sup_amount -> u64 with 0` | P: sup_amount_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:105:5: replace sup_amount -> u64 with 1` | P: sup_amount_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:119:5: replace is_transfer -> bool with false` | P: is_transfer_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:119:5: replace is_transfer -> bool with true` | P: is_transfer_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:128:5: replace transfer_sums -> (u64, u64, bool) with (0, 0, false)` | P: transfer_sums_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:128:5: replace transfer_sums -> (u64, u64, bool) with (0, 0, true)` | P: transfer_sums_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:128:5: replace transfer_sums -> (u64, u64, bool) with (0, 1, false)` | P: transfer_sums_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:128:5: replace transfer_sums -> (u64, u64, bool) with (0, 1, true)` | P: transfer_sums_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:132:13: replace < with > in transfer_sums` | P: transfer_sums_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:133:25: replace + with * in transfer_sums` | P: transfer_sums_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:133:25: replace + with - in transfer_sums` | P: transfer_sums_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:134:25: replace + with * in transfer_sums` | P: transfer_sums_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:134:25: replace + with - in transfer_sums` | P: transfer_sums_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:135:19: replace \|\| with && in transfer_sums` | P: transfer_sums_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:136:11: replace += with *= in transfer_sums` | P: transfer_sums_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:136:11: replace += with -= in transfer_sums` | P: transfer_sums_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:144:29: replace + with - in credited` | P: credited_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:145:51: replace + with * in credited` | P: credited_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:145:51: replace + with - in credited` | P: credited_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:158:5: replace code_of -> Option<Vec<u8>> with None` | P: code_of_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:166:5: replace code_in -> Option<Vec<u8>> with None` | P: code_in_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:174:5: replace credited_in -> Option<ServiceAccount> with None` | P: credited_in_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:182:5: replace psi_a_args -> Vec<u8> with vec![0]` | P: psi_a_args_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:182:5: replace psi_a_args -> Vec<u8> with vec![1]` | P: psi_a_args_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:182:5: replace psi_a_args -> Vec<u8> with vec![]` | P: psi_a_args_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:191:5: replace hash_of -> [u8; 32] with [0; 32]` | P: hash_of_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:191:5: replace hash_of -> [u8; 32] with [1; 32]` | P: hash_of_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:193:13: replace < with <= in hash_of` | P: hash_of_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:193:13: replace < with == in hash_of` | P: hash_of_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:193:13: replace < with > in hash_of` | P: hash_of_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:195:11: replace += with *= in hash_of` | P: hash_of_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:195:11: replace += with -= in hash_of` | P: hash_of_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:236:24: replace > with >= in psi_a_run` | P: psi_a_run_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:257:38: replace == with != in psi_a_run` | P: psi_a_run_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:286:8: delete ! in psi_a` | P: psi_a_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:307:5: replace sat_add -> u64 with 0` | P: sat_add_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:307:5: replace sat_add -> u64 with 1` | P: sat_add_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:307:10: replace > with < in sat_add` | P: sat_add_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:307:10: replace > with == in sat_add` | P: sat_add_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:307:10: replace > with >= in sat_add` | P: sat_add_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:307:33: replace - with / in sat_add` | P: sat_add_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:310:11: replace + with * in sat_add` | P: sat_add_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:316:5: replace free_gas -> u64 with 0` | P: free_gas_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:316:5: replace free_gas -> u64 with 1` | P: free_gas_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:338:5: replace acc_inputs -> Vec<AccumulateInput> with vec![]` | P: acc_inputs_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:340:13: replace < with > in acc_inputs` | P: acc_inputs_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:341:22: replace == with != in acc_inputs` | P: acc_inputs_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:344:11: replace += with *= in acc_inputs` | P: acc_inputs_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:344:11: replace += with -= in acc_inputs` | P: acc_inputs_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:347:13: replace < with == in acc_inputs` | P: acc_inputs_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:347:13: replace < with > in acc_inputs` | P: acc_inputs_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:356:5: replace report_inputs -> Vec<AccumulateInput> with vec![]` | P: report_inputs_loop_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:358:13: replace < with == in report_inputs` | P: report_inputs_loop_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:358:13: replace < with > in report_inputs` | P: report_inputs_loop_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:359:33: replace == with != in report_inputs` | P: report_inputs_loop_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:369:5: replace report_gas -> u64 with 0` | P: report_gas_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:369:5: replace report_gas -> u64 with 1` | P: report_gas_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:371:13: replace < with == in report_gas` | P: report_gas_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:371:13: replace < with > in report_gas` | P: report_gas_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:372:33: replace == with != in report_gas` | P: report_gas_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:382:5: replace acc_gas -> u64 with 0` | P: acc_gas_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:382:5: replace acc_gas -> u64 with 1` | P: acc_gas_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:384:13: replace < with > in acc_gas` | P: acc_gas_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:385:22: replace == with != in acc_gas` | P: acc_gas_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:388:11: replace += with *= in acc_gas` | P: acc_gas_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:388:11: replace += with -= in acc_gas` | P: acc_gas_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:391:13: replace < with == in acc_gas` | P: acc_gas_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `psi_a.rs:391:13: replace < with > in acc_gas` | P: acc_gas_spec (lean/Refines/JamAccumulate/PsiA.lean) |
| `queue.rs:21:25: replace < with <= in hash_lt` | P: hash_lt_spec (lean/Refines/JamAccumulate/Queue.lean) |
| `queue.rs:63:13: replace < with > in insert_sorted` | P: insert_sorted_spec (lean/Refines/JamAccumulate/Queue.lean) |
| `queue.rs:91:13: replace < with == in set_diff` | P: set_diff_spec (lean/Refines/JamAccumulate/Queue.lean) |
| `queue.rs:91:13: replace < with > in set_diff` | P: set_diff_spec (lean/Refines/JamAccumulate/Queue.lean) |
| `queue.rs:105:13: replace < with <= in set_insert_keys` | P: set_insert_keys_spec (lean/Refines/JamAccumulate/Queue.lean) |
| `queue.rs:105:13: replace < with == in set_insert_keys` | P: set_insert_keys_spec (lean/Refines/JamAccumulate/Queue.lean) |
| `queue.rs:105:13: replace < with > in set_insert_keys` | P: set_insert_keys_spec (lean/Refines/JamAccumulate/Queue.lean) |
| `queue.rs:107:11: replace += with *= in set_insert_keys` | P: set_insert_keys_spec (lean/Refines/JamAccumulate/Queue.lean) |
| `queue.rs:107:11: replace += with -= in set_insert_keys` | P: set_insert_keys_spec (lean/Refines/JamAccumulate/Queue.lean) |
| `queue.rs:117:13: replace < with > in clone_dict` | P: clone_dict_spec (lean/Refines/JamAccumulate/Queue.lean) |
| `queue.rs:119:11: replace += with *= in clone_dict` | P: clone_dict_spec (lean/Refines/JamAccumulate/Queue.lean) |
| `queue.rs:119:11: replace += with -= in clone_dict` | P: clone_dict_spec (lean/Refines/JamAccumulate/Queue.lean) |
| `queue.rs:129:5: replace clone_bytes -> Vec<u8> with vec![0]` | P: clone_bytes_spec (lean/Refines/JamAccumulate/Queue.lean) |
| `queue.rs:129:5: replace clone_bytes -> Vec<u8> with vec![1]` | P: clone_bytes_spec (lean/Refines/JamAccumulate/Queue.lean) |
| `queue.rs:129:5: replace clone_bytes -> Vec<u8> with vec![]` | P: clone_bytes_spec (lean/Refines/JamAccumulate/Queue.lean) |
| `queue.rs:167:13: replace < with > in clone_report` | P: clone_report_spec (lean/Refines/JamAccumulate/Queue.lean) |
| `queue.rs:169:11: replace += with *= in clone_report` | P: clone_report_spec (lean/Refines/JamAccumulate/Queue.lean) |
| `queue.rs:169:11: replace += with -= in clone_report` | P: clone_report_spec (lean/Refines/JamAccumulate/Queue.lean) |
| `seq.rs:21:5: replace fixed_gas -> i128 with -1` | P: fixed_gas_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:21:5: replace fixed_gas -> i128 with 0` | P: fixed_gas_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:21:5: replace fixed_gas -> i128 with 1` | P: fixed_gas_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:23:13: replace < with > in fixed_gas` | P: fixed_gas_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:24:15: replace + with * in fixed_gas` | P: fixed_gas_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:24:15: replace + with - in fixed_gas` | P: fixed_gas_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:25:11: replace += with *= in fixed_gas` | P: fixed_gas_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:25:11: replace += with -= in fixed_gas` | P: fixed_gas_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:29:13: replace < with > in fixed_gas` | P: fixed_gas_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:30:15: replace + with * in fixed_gas` | P: fixed_gas_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:30:15: replace + with - in fixed_gas` | P: fixed_gas_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:31:11: replace += with *= in fixed_gas` | P: fixed_gas_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:31:11: replace += with -= in fixed_gas` | P: fixed_gas_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:63:12: replace + with - in fit_or` | P: fit_or_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:72:5: replace round_services -> Vec<u32> with vec![0]` | P: round_services_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:72:5: replace round_services -> Vec<u32> with vec![1]` | P: round_services_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:72:5: replace round_services -> Vec<u32> with vec![]` | P: round_services_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:74:13: replace < with > in round_services` | P: round_services_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:80:13: replace < with > in round_services` | P: round_services_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:82:11: replace += with *= in round_services` | P: round_services_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:82:11: replace += with -= in round_services` | P: round_services_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:89:5: replace push_report_services -> Vec<u32> with vec![0]` | P: push_report_services_loop_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:89:5: replace push_report_services -> Vec<u32> with vec![1]` | P: push_report_services_loop_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:89:5: replace push_report_services -> Vec<u32> with vec![]` | P: push_report_services_loop_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:91:13: replace < with == in push_report_services` | P: push_report_services_loop_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:91:13: replace < with > in push_report_services` | P: push_report_services_loop_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:102:13: replace < with > in gas_after` | P: gas_after_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:103:15: replace + with * in gas_after` | P: gas_after_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:103:15: replace + with - in gas_after` | P: gas_after_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:104:11: replace += with *= in gas_after` | P: gas_after_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:104:11: replace += with -= in gas_after` | P: gas_after_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:107:13: replace < with == in gas_after` | P: gas_after_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:107:13: replace < with > in gas_after` | P: gas_after_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:108:15: replace - with + in gas_after` | P: gas_after_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:116:5: replace concat_xfers -> Vec<DeferredTransfer> with vec![]` | P: concat_xfers_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:118:13: replace < with > in concat_xfers` | P: concat_xfers_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:120:11: replace += with *= in concat_xfers` | P: concat_xfers_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:120:11: replace += with -= in concat_xfers` | P: concat_xfers_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:123:13: replace < with > in concat_xfers` | P: concat_xfers_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:125:11: replace += with *= in concat_xfers` | P: concat_xfers_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:125:11: replace += with -= in concat_xfers` | P: concat_xfers_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:132:5: replace append_yields -> Vec<(u32, [u8; 32])> with vec![(0, [0; 32])]` | P: append_yields_loop_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:132:5: replace append_yields -> Vec<(u32, [u8; 32])> with vec![(0, [1; 32])]` | P: append_yields_loop_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:132:5: replace append_yields -> Vec<(u32, [u8; 32])> with vec![(1, [0; 32])]` | P: append_yields_loop_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:132:5: replace append_yields -> Vec<(u32, [u8; 32])> with vec![(1, [1; 32])]` | P: append_yields_loop_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:132:5: replace append_yields -> Vec<(u32, [u8; 32])> with vec![]` | P: append_yields_loop_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:134:13: replace < with > in append_yields` | P: append_yields_loop_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:136:11: replace += with *= in append_yields` | P: append_yields_loop_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:136:11: replace += with -= in append_yields` | P: append_yields_loop_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:158:5: replace append_xfers -> Vec<DeferredTransfer> with vec![]` | P: append_xfers_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:160:13: replace < with > in append_xfers` | P: append_xfers_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:162:11: replace += with *= in append_xfers` | P: append_xfers_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:162:11: replace += with -= in append_xfers` | P: append_xfers_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:208:19: replace + with - in acc_seq` | P: acc_seq_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:208:32: replace + with * in acc_seq` | P: acc_seq_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:208:32: replace + with - in acc_seq` | P: acc_seq_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:225:14: replace -= with += in acc_seq` | P: acc_seq_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `seq.rs:225:14: replace -= with /= in acc_seq` | P: acc_seq_spec (lean/Refines/JamAccumulate/Seq.lean) |
| `stf.rs:43:5: replace no_deps -> bool with false` | P: no_deps_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:43:5: replace no_deps -> bool with true` | P: no_deps_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:43:51: replace && with \|\| in no_deps` | P: no_deps_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:48:5: replace push_flat with ()` | P: push_flat_outer_spec, push_flat_inner_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:49:13: replace < with <= in push_flat` | P: push_flat_outer_spec, push_flat_inner_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:49:13: replace < with == in push_flat` | P: push_flat_outer_spec, push_flat_inner_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:49:13: replace < with > in push_flat` | P: push_flat_outer_spec, push_flat_inner_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:52:17: replace < with <= in push_flat` | P: push_flat_outer_spec, push_flat_inner_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:52:17: replace < with == in push_flat` | P: push_flat_outer_spec, push_flat_inner_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:52:17: replace < with > in push_flat` | P: push_flat_outer_spec, push_flat_inner_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:54:15: replace += with *= in push_flat` | P: push_flat_outer_spec, push_flat_inner_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:54:15: replace += with -= in push_flat` | P: push_flat_outer_spec, push_flat_inner_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:56:11: replace += with *= in push_flat` | P: push_flat_outer_spec, push_flat_inner_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:56:11: replace += with -= in push_flat` | P: push_flat_outer_spec, push_flat_inner_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:68:5: replace acc_prep -> (Vec<WorkReport>, Vec<ReadyEntry>, i128, u128) with (vec![], vec![], -1, 0)` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:68:5: replace acc_prep -> (Vec<WorkReport>, Vec<ReadyEntry>, i128, u128) with (vec![], vec![], -1, 1)` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:68:5: replace acc_prep -> (Vec<WorkReport>, Vec<ReadyEntry>, i128, u128) with (vec![], vec![], 0, 0)` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:68:5: replace acc_prep -> (Vec<WorkReport>, Vec<ReadyEntry>, i128, u128) with (vec![], vec![], 0, 1)` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:68:5: replace acc_prep -> (Vec<WorkReport>, Vec<ReadyEntry>, i128, u128) with (vec![], vec![], 1, 0)` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:68:5: replace acc_prep -> (Vec<WorkReport>, Vec<ReadyEntry>, i128, u128) with (vec![], vec![], 1, 1)` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:69:18: replace == with != in acc_prep` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:69:44: replace % with + in acc_prep` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:69:44: replace % with / in acc_prep` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:74:13: replace < with <= in acc_prep` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:74:13: replace < with == in acc_prep` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:74:13: replace < with > in acc_prep` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:80:11: replace += with *= in acc_prep` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:80:11: replace += with -= in acc_prep` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:85:30: replace < with <= in acc_prep` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:85:30: replace < with == in acc_prep` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:85:30: replace < with > in acc_prep` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:90:13: replace < with <= in acc_prep` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:90:13: replace < with == in acc_prep` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:90:13: replace < with > in acc_prep` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:92:11: replace += with *= in acc_prep` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:92:11: replace += with -= in acc_prep` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:98:13: replace < with <= in acc_prep` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:98:13: replace < with == in acc_prep` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:98:13: replace < with > in acc_prep` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:100:11: replace += with *= in acc_prep` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:100:11: replace += with -= in acc_prep` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:105:13: replace < with <= in acc_prep` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:105:13: replace < with == in acc_prep` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:105:13: replace < with > in acc_prep` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:106:11: replace += with *= in acc_prep` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:106:11: replace += with -= in acc_prep` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:107:11: replace += with *= in acc_prep` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:107:11: replace += with -= in acc_prep` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:109:43: replace * with + in acc_prep` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:109:43: replace * with / in acc_prep` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:109:71: replace + with * in acc_prep` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:109:71: replace + with - in acc_prep` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:111:18: replace >= with < in acc_prep` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:112:39: replace + with * in acc_prep` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:112:39: replace + with - in acc_prep` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:112:44: replace / with % in acc_prep` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:112:44: replace / with * in acc_prep` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:112:61: replace + with * in acc_prep` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:112:61: replace + with - in acc_prep` | P: acc_prep_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:163:13: replace < with > in acc_stats` | P: acc_stats_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:166:17: replace < with <= in acc_stats` | P: acc_stats_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:166:17: replace < with == in acc_stats` | P: acc_stats_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:166:17: replace < with > in acc_stats` | P: acc_stats_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:168:15: replace += with *= in acc_stats` | P: acc_stats_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:168:15: replace += with -= in acc_stats` | P: acc_stats_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:170:11: replace += with *= in acc_stats` | P: acc_stats_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:170:11: replace += with -= in acc_stats` | P: acc_stats_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:173:13: replace < with > in acc_stats` | P: acc_stats_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:175:11: replace += with *= in acc_stats` | P: acc_stats_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:175:11: replace += with -= in acc_stats` | P: acc_stats_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:188:17: replace < with > in acc_stats` | P: acc_stats_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:191:21: replace < with <= in acc_stats` | P: acc_stats_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:191:21: replace < with == in acc_stats` | P: acc_stats_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:191:21: replace < with > in acc_stats` | P: acc_stats_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:192:34: replace == with != in acc_stats` | P: acc_stats_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:193:23: replace += with *= in acc_stats` | P: acc_stats_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:193:23: replace += with -= in acc_stats` | P: acc_stats_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:195:19: replace += with *= in acc_stats` | P: acc_stats_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:195:19: replace += with -= in acc_stats` | P: acc_stats_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:197:15: replace += with *= in acc_stats` | P: acc_stats_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:197:15: replace += with -= in acc_stats` | P: acc_stats_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:201:17: replace < with > in acc_stats` | P: acc_stats_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:202:26: replace == with != in acc_stats` | P: acc_stats_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:203:20: replace += with *= in acc_stats` | P: acc_stats_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:203:20: replace += with -= in acc_stats` | P: acc_stats_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:205:15: replace += with *= in acc_stats` | P: acc_stats_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:205:15: replace += with -= in acc_stats` | P: acc_stats_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:245:13: replace < with <= in accumulate` | P: accumulate_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:245:13: replace < with == in accumulate` | P: accumulate_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:245:13: replace < with > in accumulate` | P: accumulate_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:250:11: replace += with *= in accumulate` | P: accumulate_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:250:11: replace += with -= in accumulate` | P: accumulate_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:255:13: replace < with <= in accumulate` | P: accumulate_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:255:13: replace < with == in accumulate` | P: accumulate_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:255:13: replace < with > in accumulate` | P: accumulate_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:257:11: replace += with *= in accumulate` | P: accumulate_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:257:11: replace += with -= in accumulate` | P: accumulate_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:260:19: replace == with != in accumulate` | P: accumulate_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:260:45: replace % with + in accumulate` | P: accumulate_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:260:45: replace % with / in accumulate` | P: accumulate_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:261:27: replace >= with < in accumulate` | P: accumulate_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:261:46: replace - with + in accumulate` | P: accumulate_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:261:46: replace - with / in accumulate` | P: accumulate_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:264:15: replace < with <= in accumulate` | P: accumulate_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:264:15: replace < with == in accumulate` | P: accumulate_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:264:15: replace < with > in accumulate` | P: accumulate_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:266:28: replace + with * in accumulate` | P: accumulate_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:266:28: replace + with - in accumulate` | P: accumulate_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:266:40: replace - with + in accumulate` | P: accumulate_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:266:40: replace - with / in accumulate` | P: accumulate_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:266:54: replace % with + in accumulate` | P: accumulate_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:266:54: replace % with / in accumulate` | P: accumulate_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:267:14: replace == with != in accumulate` | P: accumulate_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:269:21: replace < with <= in accumulate` | P: accumulate_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:269:21: replace < with == in accumulate` | P: accumulate_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:269:21: replace < with > in accumulate` | P: accumulate_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:271:34: replace < with <= in accumulate` | P: accumulate_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:271:34: replace < with == in accumulate` | P: accumulate_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:271:34: replace < with > in accumulate` | P: accumulate_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:276:13: replace += with *= in accumulate` | P: accumulate_spec (lean/Refines/JamAccumulate/Stf.lean) |
| `stf.rs:276:13: replace += with -= in accumulate` | P: accumulate_spec (lean/Refines/JamAccumulate/Stf.lean) |

### jam-assurances

| mutant | outcome |
|---|---|
| `lib.rs:40:10: replace < with <= in bit_at` | T |
| `lib.rs:140:15: replace - with + in two_thirds` | T |
| `lib.rs:187:13: replace < with <= in available_encodings` | E: at c = \|ρ\| no assurance has that bit (bit_at reads false past the end), so the extra round is never available and never indexes ρ |

### jam-authorization

| mutant | outcome |
|---|---|
| `lib.rs:86:28: replace > with >= in keep_last` | E: at \|p\| = room both branches start at index 0 |

### jam-bandersnatch

| mutant | outcome |
|---|---|
| `bytes.rs:17:19: replace % with + in push_u64_le` | T |
| `codec.rs:20:27: replace \| with ^ in encode` | E: y < q < 2^255, so the top bit of out[31] is 0 before the sign bit is set; \| and ^ agree |
| `edwards.rs:42:5: replace valid -> bool with true` | T |
| `edwards.rs:104:5: replace is_zero -> bool with false` | T |
| `h2c.rs:23:31: replace % with + in expand_message_xmd` | E at the only call (len = 96, hash_to_curve): these change ell (to at least 2 blocks) or the encoded length octets (96 / 256 = 0, 96 mod 256 = 96 under each), and output is cut to len. The theorem (expand_message_xmd96_spec) is also stated for len = 96 only |
| `h2c.rs:24:20: replace + with * in expand_message_xmd` | E at the only call (len = 96, hash_to_curve): these change ell (to at least 2 blocks) or the encoded length octets (96 / 256 = 0, 96 mod 256 = 96 under each), and output is cut to len. The theorem (expand_message_xmd96_spec) is also stated for len = 96 only |
| `h2c.rs:24:26: replace / with % in expand_message_xmd` | E at the only call (len = 96, hash_to_curve): these change ell (to at least 2 blocks) or the encoded length octets (96 / 256 = 0, 96 mod 256 = 96 under each), and output is cut to len. The theorem (expand_message_xmd96_spec) is also stated for len = 96 only |
| `h2c.rs:24:26: replace / with * in expand_message_xmd` | E at the only call (len = 96, hash_to_curve): these change ell (to at least 2 blocks) or the encoded length octets (96 / 256 = 0, 96 mod 256 = 96 under each), and output is cut to len. The theorem (expand_message_xmd96_spec) is also stated for len = 96 only |
| `h2c.rs:32:18: replace / with * in expand_message_xmd` | E at the only call (len = 96, hash_to_curve): these change ell (to at least 2 blocks) or the encoded length octets (96 / 256 = 0, 96 mod 256 = 96 under each), and output is cut to len. The theorem (expand_message_xmd96_spec) is also stated for len = 96 only |
| `h2c.rs:32:24: replace % with + in expand_message_xmd` | E at the only call (len = 96, hash_to_curve): these change ell (to at least 2 blocks) or the encoded length octets (96 / 256 = 0, 96 mod 256 = 96 under each), and output is cut to len. The theorem (expand_message_xmd96_spec) is also stated for len = 96 only |
| `h2c.rs:32:24: replace % with / in expand_message_xmd` | E at the only call (len = 96, hash_to_curve): these change ell (to at least 2 blocks) or the encoded length octets (96 / 256 = 0, 96 mod 256 = 96 under each), and output is cut to len. The theorem (expand_message_xmd96_spec) is also stated for len = 96 only |
| `h2c.rs:33:18: replace % with + in expand_message_xmd` | E at the only call (len = 96, hash_to_curve): these change ell (to at least 2 blocks) or the encoded length octets (96 / 256 = 0, 96 mod 256 = 96 under each), and output is cut to len. The theorem (expand_message_xmd96_spec) is also stated for len = 96 only |
| `h2c.rs:45:13: replace < with <= in expand_message_xmd` | E at the only call (len = 96, hash_to_curve): these change ell (to at least 2 blocks) or the encoded length octets (96 / 256 = 0, 96 mod 256 = 96 under each), and output is cut to len. The theorem (expand_message_xmd96_spec) is also stated for len = 96 only |
| `h2c.rs:52:20: replace % with + in expand_message_xmd` | E: (k + 256) as u8 = k mod 256 for the block counter k ≤ ell |
| `h2c.rs:60:24: replace < with <= in expand_message_xmd` | E: out holds ell·64 ≥ len octets, so j < len stops the loop first |
| `h2c.rs:77:13: replace < with <= in field_from_be48` | E: fr::from_int already reduces any integer below 2^256 (its Montgomery product a·R² stays below q·2^256), so skipping or repeating the explicit subtractions leaves the element unchanged; checked by the 48-octet cases in tests/mutation.rs, which these mutants pass |
| `h2c.rs:77:13: replace < with == in field_from_be48` | E: fr::from_int already reduces any integer below 2^256 (its Montgomery product a·R² stays below q·2^256), so skipping or repeating the explicit subtractions leaves the element unchanged; checked by the 48-octet cases in tests/mutation.rs, which these mutants pass |
| `h2c.rs:77:13: replace < with > in field_from_be48` | E: fr::from_int already reduces any integer below 2^256 (its Montgomery product a·R² stays below q·2^256), so skipping or repeating the explicit subtractions leaves the element unchanged; checked by the 48-octet cases in tests/mutation.rs, which these mutants pass |
| `pedersen.rs:85:29: replace \|\| with && in verify` | P: verify_spec (lean/Refines/JamBandersnatch/Thin.lean) |
| `pedersen.rs:85:52: replace \|\| with && in verify` | P: verify_spec (lean/Refines/JamBandersnatch/Thin.lean) |
| `thin.rs:99:29: replace \|\| with && in verify` | P: verify_spec (lean/Refines/JamBandersnatch/Thin.lean) |
| `thin.rs:99:53: replace \|\| with && in verify` | P: verify_spec (lean/Refines/JamBandersnatch/Thin.lean) |
| `thin.rs:125:26: replace < with <= in output` | E: at \|sig\| = 32 both give n = 32 |
| `transcript.rs:24:21: replace + with * in squeeze` | E: these squeeze more blocks than ⌈n / 64⌉, and the output is cut to n octets |
| `transcript.rs:24:27: replace / with % in squeeze` | E: these squeeze more blocks than ⌈n / 64⌉, and the output is cut to n octets |
| `transcript.rs:24:27: replace / with * in squeeze` | E: these squeeze more blocks than ⌈n / 64⌉, and the output is cut to n octets |
| `transcript.rs:27:13: replace < with <= in squeeze` | E: these squeeze more blocks than ⌈n / 64⌉, and the output is cut to n octets |
| `transcript.rs:37:13: replace < with <= in squeeze` | P: squeeze_spec (lean/Refines/JamBandersnatch/Transcript.lean) |
| `transcript.rs:37:17: replace && with \|\| in squeeze` | P: squeeze_spec (lean/Refines/JamBandersnatch/Transcript.lean) |
| `transcript.rs:37:22: replace < with <= in squeeze` | E: out holds ≥ n octets, so j < n stops the loop first |

### jam-block

| mutant | outcome |
|---|---|
| `encode.rs:22:5: replace preimage_part with ()` | P: preimage_part_spec (lean/Refines/JamBlock/Encode.lean) |
| `encode.rs:24:13: replace < with <= in preimage_part` | P: preimage_part_spec (lean/Refines/JamBlock/Encode.lean) |
| `encode.rs:24:13: replace < with == in preimage_part` | P: preimage_part_spec (lean/Refines/JamBlock/Encode.lean) |
| `encode.rs:24:13: replace < with > in preimage_part` | P: preimage_part_spec (lean/Refines/JamBlock/Encode.lean) |
| `encode.rs:28:11: replace += with *= in preimage_part` | P: preimage_part_spec (lean/Refines/JamBlock/Encode.lean) |
| `encode.rs:28:11: replace += with -= in preimage_part` | P: preimage_part_spec (lean/Refines/JamBlock/Encode.lean) |
| `encode.rs:35:5: replace guarantee_part with ()` | P: guarantee_part_spec (lean/Refines/JamBlock/Encode.lean) |
| `encode.rs:37:13: replace < with <= in guarantee_part` | P: guarantee_part_spec (lean/Refines/JamBlock/Encode.lean) |
| `encode.rs:37:13: replace < with == in guarantee_part` | P: guarantee_part_spec (lean/Refines/JamBlock/Encode.lean) |
| `encode.rs:37:13: replace < with > in guarantee_part` | P: guarantee_part_spec (lean/Refines/JamBlock/Encode.lean) |
| `encode.rs:44:11: replace += with *= in guarantee_part` | P: guarantee_part_spec (lean/Refines/JamBlock/Encode.lean) |
| `encode.rs:44:11: replace += with -= in guarantee_part` | P: guarantee_part_spec (lean/Refines/JamBlock/Encode.lean) |
| `encode.rs:54:5: replace extrinsic_hash -> Hash with Default::default()` | P: extrinsic_hash_spec (lean/Refines/JamBlock/Encode.lean) |
| `import.rs:64:5: replace clone_recents -> Vec<jam_codec::RecentBlock> with vec![]` | P: clone_recents_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:66:13: replace < with <= in clone_recents` | P: clone_recents_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:66:13: replace < with == in clone_recents` | P: clone_recents_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:66:13: replace < with > in clone_recents` | P: clone_recents_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:68:11: replace += with *= in clone_recents` | P: clone_recents_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:68:11: replace += with -= in clone_recents` | P: clone_recents_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:74:5: replace copy_hashes -> Vec<Hash> with vec![Default::default()]` | P: copy_hashes_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:74:5: replace copy_hashes -> Vec<Hash> with vec![]` | P: copy_hashes_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:76:13: replace < with <= in copy_hashes` | P: copy_hashes_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:76:13: replace < with == in copy_hashes` | P: copy_hashes_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:76:13: replace < with > in copy_hashes` | P: copy_hashes_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:78:11: replace += with *= in copy_hashes` | P: copy_hashes_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:78:11: replace += with -= in copy_hashes` | P: copy_hashes_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:84:5: replace hashes_eq -> bool with false` | P: hashes_eq_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:84:5: replace hashes_eq -> bool with true` | P: hashes_eq_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:84:16: replace != with == in hashes_eq` | P: hashes_eq_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:88:13: replace < with <= in hashes_eq` | P: hashes_eq_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:88:13: replace < with == in hashes_eq` | P: hashes_eq_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:88:13: replace < with > in hashes_eq` | P: hashes_eq_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:89:12: delete ! in hashes_eq` | P: hashes_eq_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:92:11: replace += with *= in hashes_eq` | P: hashes_eq_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:92:11: replace += with -= in hashes_eq` | P: hashes_eq_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:100:5: replace epoch_mark_eq -> bool with false` | P: epoch_mark_eq_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:100:5: replace epoch_mark_eq -> bool with true` | P: epoch_mark_eq_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:101:9: delete match arm (None, None) in epoch_mark_eq` | P: epoch_mark_eq_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:102:9: delete match arm (Some(x), Some(y)) in epoch_mark_eq` | P: epoch_mark_eq_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:103:16: delete ! in epoch_mark_eq` | P: epoch_mark_eq_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:103:49: replace \|\| with && in epoch_mark_eq` | P: epoch_mark_eq_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:103:52: delete ! in epoch_mark_eq` | P: epoch_mark_eq_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:106:35: replace != with == in epoch_mark_eq` | P: epoch_mark_eq_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:110:21: replace < with <= in epoch_mark_eq` | P: epoch_mark_eq_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:110:21: replace < with == in epoch_mark_eq` | P: epoch_mark_eq_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:110:21: replace < with > in epoch_mark_eq` | P: epoch_mark_eq_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:111:20: delete ! in epoch_mark_eq` | P: epoch_mark_eq_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:112:21: replace \|\| with && in epoch_mark_eq` | P: epoch_mark_eq_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:112:24: delete ! in epoch_mark_eq` | P: epoch_mark_eq_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:116:19: replace += with *= in epoch_mark_eq` | P: epoch_mark_eq_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:116:19: replace += with -= in epoch_mark_eq` | P: epoch_mark_eq_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:126:5: replace tickets_mark_eq -> bool with false` | P: tickets_mark_eq_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:126:5: replace tickets_mark_eq -> bool with true` | P: tickets_mark_eq_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:127:9: delete match arm (None, None) in tickets_mark_eq` | P: tickets_mark_eq_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:128:9: delete match arm (Some(x), Some(y)) in tickets_mark_eq` | P: tickets_mark_eq_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:129:24: replace != with == in tickets_mark_eq` | P: tickets_mark_eq_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:133:21: replace < with <= in tickets_mark_eq` | P: tickets_mark_eq_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:133:21: replace < with == in tickets_mark_eq` | P: tickets_mark_eq_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:133:21: replace < with > in tickets_mark_eq` | P: tickets_mark_eq_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:134:20: delete ! in tickets_mark_eq` | P: tickets_mark_eq_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:134:49: replace \|\| with && in tickets_mark_eq` | P: tickets_mark_eq_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:134:65: replace != with == in tickets_mark_eq` | P: tickets_mark_eq_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:137:19: replace += with *= in tickets_mark_eq` | P: tickets_mark_eq_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:137:19: replace += with -= in tickets_mark_eq` | P: tickets_mark_eq_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:147:5: replace eds -> Vec<Hash> with vec![Default::default()]` | P: eds_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:147:5: replace eds -> Vec<Hash> with vec![]` | P: eds_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:149:13: replace < with <= in eds` | P: eds_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:149:13: replace < with == in eds` | P: eds_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:149:13: replace < with > in eds` | P: eds_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:151:11: replace += with *= in eds` | P: eds_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:151:11: replace += with -= in eds` | P: eds_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:157:5: replace push_hashes with ()` | P: push_hashes_loop_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:158:13: replace < with <= in push_hashes` | P: push_hashes_loop_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:158:13: replace < with == in push_hashes` | P: push_hashes_loop_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:158:13: replace < with > in push_hashes` | P: push_hashes_loop_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:160:11: replace += with *= in push_hashes` | P: push_hashes_loop_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:160:11: replace += with -= in push_hashes` | P: push_hashes_loop_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:165:5: replace push_keys with ()` | P: push_keys_loop_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:166:13: replace < with <= in push_keys` | P: push_keys_loop_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:166:13: replace < with == in push_keys` | P: push_keys_loop_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:166:13: replace < with > in push_keys` | P: push_keys_loop_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:168:11: replace += with *= in push_keys` | P: push_keys_loop_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:168:11: replace += with -= in push_keys` | P: push_keys_loop_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:173:5: replace push_ready with ()` | P: push_ready_loop_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:174:13: replace < with <= in push_ready` | P: push_ready_loop_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:174:13: replace < with == in push_ready` | P: push_ready_loop_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:174:13: replace < with > in push_ready` | P: push_ready_loop_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:176:11: replace += with *= in push_ready` | P: push_ready_loop_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:176:11: replace += with -= in push_ready` | P: push_ready_loop_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:185:13: replace < with <= in known_packages` | P: known_packages_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:185:13: replace < with == in known_packages` | P: known_packages_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:185:13: replace < with > in known_packages` | P: known_packages_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:187:11: replace += with *= in known_packages` | P: known_packages_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:187:11: replace += with -= in known_packages` | P: known_packages_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:190:13: replace < with <= in known_packages` | P: known_packages_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:190:13: replace < with == in known_packages` | P: known_packages_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:190:13: replace < with > in known_packages` | P: known_packages_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:192:11: replace += with *= in known_packages` | P: known_packages_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:192:11: replace += with -= in known_packages` | P: known_packages_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:195:13: replace < with <= in known_packages` | P: known_packages_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:195:13: replace < with == in known_packages` | P: known_packages_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:195:13: replace < with > in known_packages` | P: known_packages_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:197:11: replace += with *= in known_packages` | P: known_packages_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:197:11: replace += with -= in known_packages` | P: known_packages_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:200:13: replace < with <= in known_packages` | P: known_packages_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:200:13: replace < with == in known_packages` | P: known_packages_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:200:13: replace < with > in known_packages` | P: known_packages_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:204:11: replace += with *= in known_packages` | P: known_packages_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:204:11: replace += with -= in known_packages` | P: known_packages_spec (lean/Refines/JamBlock/ImportHelpers.lean) |
| `import.rs:225:5: replace collect_guarantees with ()` | P: collect_guarantees_loop_spec (lean/Refines/JamBlock/Inputs.lean) |
| `import.rs:226:13: replace < with <= in collect_guarantees` | P: collect_guarantees_loop_spec (lean/Refines/JamBlock/Inputs.lean) |
| `import.rs:226:13: replace < with == in collect_guarantees` | P: collect_guarantees_loop_spec (lean/Refines/JamBlock/Inputs.lean) |
| `import.rs:226:13: replace < with > in collect_guarantees` | P: collect_guarantees_loop_spec (lean/Refines/JamBlock/Inputs.lean) |
| `import.rs:231:11: replace += with *= in collect_guarantees` | P: collect_guarantees_loop_spec (lean/Refines/JamBlock/Inputs.lean) |
| `import.rs:231:11: replace += with -= in collect_guarantees` | P: collect_guarantees_loop_spec (lean/Refines/JamBlock/Inputs.lean) |
| `import.rs:236:5: replace collect_assurances with ()` | P: collect_assurances_loop_spec (lean/Refines/JamBlock/Inputs.lean) |
| `import.rs:237:13: replace < with <= in collect_assurances` | P: collect_assurances_loop_spec (lean/Refines/JamBlock/Inputs.lean) |
| `import.rs:237:13: replace < with == in collect_assurances` | P: collect_assurances_loop_spec (lean/Refines/JamBlock/Inputs.lean) |
| `import.rs:237:13: replace < with > in collect_assurances` | P: collect_assurances_loop_spec (lean/Refines/JamBlock/Inputs.lean) |
| `import.rs:240:11: replace += with *= in collect_assurances` | P: collect_assurances_loop_spec (lean/Refines/JamBlock/Inputs.lean) |
| `import.rs:240:11: replace += with -= in collect_assurances` | P: collect_assurances_loop_spec (lean/Refines/JamBlock/Inputs.lean) |
| `import.rs:260:5: replace header_stage -> Result<(), BlockError> with Ok(())` | P: header_stage_spec (lean/Refines/JamBlock/StageHeader.lean) |
| `import.rs:260:8: delete ! in header_stage` | P: header_stage_spec (lean/Refines/JamBlock/StageHeader.lean) |
| `import.rs:261:61: replace - with + in header_stage` | P: header_stage_spec (lean/Refines/JamBlock/StageHeader.lean) |
| `import.rs:261:61: replace - with / in header_stage` | P: header_stage_spec (lean/Refines/JamBlock/StageHeader.lean) |
| `import.rs:262:12: delete ! in header_stage` | P: header_stage_spec (lean/Refines/JamBlock/StageHeader.lean) |
| `import.rs:266:8: delete ! in header_stage` | P: header_stage_spec (lean/Refines/JamBlock/StageHeader.lean) |
| `import.rs:269:8: delete ! in header_stage` | P: header_stage_spec (lean/Refines/JamBlock/StageHeader.lean) |
| `import.rs:291:8: delete ! in disputes_stage` | P: disputes_stage_spec (lean/Refines/JamBlock/StagesPre.lean) |
| `import.rs:321:8: delete ! in safrole_stage` | P: safrole_stage_spec (lean/Refines/JamBlock/StagesPre.lean) |
| `import.rs:324:8: delete ! in safrole_stage` | P: safrole_stage_spec (lean/Refines/JamBlock/StagesPre.lean) |
| `import.rs:332:5: replace seal_stage -> Result<(), BlockError> with Ok(())` | P: seal_stage_spec (lean/Refines/JamBlock/StagesPre.lean) |
| `import.rs:332:34: replace >= with < in seal_stage` | P: seal_stage_spec (lean/Refines/JamBlock/StagesPre.lean) |
| `import.rs:338:8: delete ! in seal_stage` | P: seal_stage_spec (lean/Refines/JamBlock/StagesPre.lean) |
| `import.rs:363:5: replace assurances_stage -> Result<(Vec<jam_codec::WorkReport>, Vec<Option<AvailAssignment>>), BlockError> with Ok((vec![], vec![None]))` | P: assurances_stage_spec (lean/Refines/JamBlock/StagesPre.lean) |
| `import.rs:363:5: replace assurances_stage -> Result<(Vec<jam_codec::WorkReport>, Vec<Option<AvailAssignment>>), BlockError> with Ok((vec![], vec![]))` | P: assurances_stage_spec (lean/Refines/JamBlock/StagesPre.lean) |
| `import.rs:434:5: replace acc_outputs -> Vec<AccOutput> with vec![]` | P: acc_outputs_spec (lean/Refines/JamBlock/StagesPost.lean) |
| `import.rs:436:13: replace < with <= in acc_outputs` | P: acc_outputs_spec (lean/Refines/JamBlock/StagesPost.lean) |
| `import.rs:436:13: replace < with == in acc_outputs` | P: acc_outputs_spec (lean/Refines/JamBlock/StagesPost.lean) |
| `import.rs:436:13: replace < with > in acc_outputs` | P: acc_outputs_spec (lean/Refines/JamBlock/StagesPost.lean) |
| `import.rs:438:11: replace += with *= in acc_outputs` | P: acc_outputs_spec (lean/Refines/JamBlock/StagesPost.lean) |
| `import.rs:438:11: replace += with -= in acc_outputs` | P: acc_outputs_spec (lean/Refines/JamBlock/StagesPost.lean) |
| `import.rs:444:5: replace acc_stats -> Vec<jam_work::AccStat> with vec![]` | P: acc_stats_spec (lean/Refines/JamBlock/StagesPost.lean) |
| `import.rs:446:13: replace < with <= in acc_stats` | P: acc_stats_spec (lean/Refines/JamBlock/StagesPost.lean) |
| `import.rs:446:13: replace < with == in acc_stats` | P: acc_stats_spec (lean/Refines/JamBlock/StagesPost.lean) |
| `import.rs:446:13: replace < with > in acc_stats` | P: acc_stats_spec (lean/Refines/JamBlock/StagesPost.lean) |
| `import.rs:449:11: replace += with *= in acc_stats` | P: acc_stats_spec (lean/Refines/JamBlock/StagesPost.lean) |
| `import.rs:449:11: replace += with -= in acc_stats` | P: acc_stats_spec (lean/Refines/JamBlock/StagesPost.lean) |
| `import.rs:692:45: replace * with + in import_block` | P: import_block_spec_pvm (lean/Refines/JamBlock/Wrapper.lean): the result is lifted from importBlockWith with the ring domain ringDomainOf P, so the domain size is pinned |
| `import.rs:692:45: replace * with / in import_block` | P: import_block_spec_pvm (lean/Refines/JamBlock/Wrapper.lean): the result is lifted from importBlockWith with the ring domain ringDomainOf P, so the domain size is pinned |
| `serialize.rs:30:30: replace < with <= in <impl Key for Key31>::key_cmp` | E: the comparison runs only where the octets differ, where < and <= agree |
| `serialize.rs:85:34: replace - with + in key_of_preimage` | P: key_of_preimage_spec (lean/Refines/JamBlock/Serialize.lean) |
| `serialize.rs:85:34: replace - with / in key_of_preimage` | P: key_of_preimage_spec (lean/Refines/JamBlock/Serialize.lean) |
| `serialize.rs:196:5: replace encode_accumulated with ()` | T |
| `serialize.rs:197:13: replace < with > in encode_accumulated` | T |
| `serialize.rs:199:11: replace += with *= in encode_accumulated` | T |
| `serialize.rs:199:11: replace += with -= in encode_accumulated` | T |
| `serialize.rs:291:5: replace encode_ready_entry with ()` | P: encode_ready_entry_spec (lean/Refines/JamBlock/Serialize.lean) |
| `serialize.rs:297:5: replace encode_ready_queue with ()` | P: encode_ready_queue_spec (lean/Refines/JamBlock/Serialize.lean) |
| `serialize.rs:299:13: replace < with <= in encode_ready_queue` | P: encode_ready_queue_spec (lean/Refines/JamBlock/Serialize.lean) |
| `serialize.rs:299:13: replace < with == in encode_ready_queue` | P: encode_ready_queue_spec (lean/Refines/JamBlock/Serialize.lean) |
| `serialize.rs:299:13: replace < with > in encode_ready_queue` | P: encode_ready_queue_spec (lean/Refines/JamBlock/Serialize.lean) |
| `serialize.rs:301:11: replace += with *= in encode_ready_queue` | P: encode_ready_queue_spec (lean/Refines/JamBlock/Serialize.lean) |
| `serialize.rs:301:11: replace += with -= in encode_ready_queue` | P: encode_ready_queue_spec (lean/Refines/JamBlock/Serialize.lean) |
| `serialize.rs:307:5: replace encode_ready with ()` | P: encode_ready_spec (lean/Refines/JamBlock/Serialize.lean) |
| `serialize.rs:308:13: replace < with > in encode_ready` | P: encode_ready_spec (lean/Refines/JamBlock/Serialize.lean) |
| `serialize.rs:310:11: replace += with *= in encode_ready` | P: encode_ready_spec (lean/Refines/JamBlock/Serialize.lean) |
| `serialize.rs:310:11: replace += with -= in encode_ready` | P: encode_ready_spec (lean/Refines/JamBlock/Serialize.lean) |
| `serialize.rs:316:5: replace account_info -> Vec<u8> with vec![0]` | P: account_info_spec (lean/Refines/JamBlock/Serialize.lean) |
| `serialize.rs:316:5: replace account_info -> Vec<u8> with vec![1]` | P: account_info_spec (lean/Refines/JamBlock/Serialize.lean) |
| `serialize.rs:316:5: replace account_info -> Vec<u8> with vec![]` | P: account_info_spec (lean/Refines/JamBlock/Serialize.lean) |
| `serialize.rs:458:5: replace encode_recent with ()` | P: encode_recent_spec (lean/Refines/JamBlock/StateRoot.lean) |

### jam-bls12381

| mutant | outcome |
|---|---|
| `fq12.rs:75:27: replace && with \|\| in eq` | T |
| `fq2.rs:67:5: replace is_zero -> bool with true` | T |
| `fq2.rs:67:23: replace && with \|\| in is_zero` | T |
| `fq2.rs:76:24: replace && with \|\| in eq` | T |
| `fq6.rs:72:27: replace && with \|\| in eq` | T |
| `fq6.rs:72:52: replace && with \|\| in eq` | T |
| `g1.rs:43:26: replace \|\| with && in dbl` | E: for Z = 0 both give a point with Z = 0, the identity to every reader (to_aff, add_j, add_mixed, in_subgroup check Z first); Y = 0 with Z ≠ 0 needs a point of order 2, and #E(Fq) is odd (cofactor and r both odd) |
| `g1.rs:159:5: replace in_subgroup -> bool with true` | T |
| `g1.rs:182:40: replace - with + in decode_uncompressed` | T |
| `g1.rs:192:33: replace && with \|\| in decode_uncompressed` | T |
| `g1.rs:197:30: replace \|\| with && in decode_uncompressed` | T |
| `g1.rs:281:5: replace window -> usize with 1` | E: window(n) only picks the bucket width; msm gives the same sum for any width ≥ 1 |
| `g1.rs:282:37: replace * with + in window` | E: window(n) only picks the bucket width; msm gives the same sum for any width ≥ 1 (each mutant here still yields a width in [1, 17], and window_digit reads 0 above bit 255) |
| `g1.rs:282:37: replace * with / in window` | E: window(n) only picks the bucket width; msm gives the same sum for any width ≥ 1 (each mutant here still yields a width in [1, 17], and window_digit reads 0 above bit 255) |
| `g1.rs:282:42: replace + with * in window` | E: window(n) only picks the bucket width; msm gives the same sum for any width ≥ 1 (each mutant here still yields a width in [1, 17], and window_digit reads 0 above bit 255) |
| `g1.rs:284:13: replace < with <= in window` | E: window(n) only picks the bucket width; msm gives the same sum for any width ≥ 1 (each mutant here still yields a width in [1, 17], and window_digit reads 0 above bit 255) |
| `g1.rs:284:13: replace < with == in window` | E: window(n) only picks the bucket width; msm gives the same sum for any width ≥ 1 (each mutant here still yields a width in [1, 17], and window_digit reads 0 above bit 255) |
| `g1.rs:284:13: replace < with > in window` | E: window(n) only picks the bucket width; msm gives the same sum for any width ≥ 1 (each mutant here still yields a width in [1, 17], and window_digit reads 0 above bit 255) |
| `g1.rs:285:34: replace + with * in window` | E: window(n) only picks the bucket width; msm gives the same sum for any width ≥ 1 (each mutant here still yields a width in [1, 17], and window_digit reads 0 above bit 255) |
| `g1.rs:285:34: replace + with - in window` | E: window(n) only picks the bucket width; msm gives the same sum for any width ≥ 1 (each mutant here still yields a width in [1, 17], and window_digit reads 0 above bit 255) |
| `g1.rs:285:38: replace - with + in window` | E: window(n) only picks the bucket width; msm gives the same sum for any width ≥ 1 (each mutant here still yields a width in [1, 17], and window_digit reads 0 above bit 255) |
| `g1.rs:285:38: replace - with / in window` | E: window(n) only picks the bucket width; msm gives the same sum for any width ≥ 1 (each mutant here still yields a width in [1, 17], and window_digit reads 0 above bit 255) |
| `g1.rs:285:43: replace / with % in window` | E: window(n) only picks the bucket width; msm gives the same sum for any width ≥ 1 (each mutant here still yields a width in [1, 17], and window_digit reads 0 above bit 255) |
| `g1.rs:285:43: replace / with * in window` | E: window(n) only picks the bucket width; msm gives the same sum for any width ≥ 1 (each mutant here still yields a width in [1, 17], and window_digit reads 0 above bit 255) |
| `g1.rs:285:48: replace * with + in window` | E: window(n) only picks the bucket width; msm gives the same sum for any width ≥ 1 (each mutant here still yields a width in [1, 17], and window_digit reads 0 above bit 255) |
| `g1.rs:285:48: replace * with / in window` | E: window(n) only picks the bucket width; msm gives the same sum for any width ≥ 1 (each mutant here still yields a width in [1, 17], and window_digit reads 0 above bit 255) |
| `g1.rs:285:53: replace + with * in window` | E: window(n) only picks the bucket width; msm gives the same sum for any width ≥ 1 (each mutant here still yields a width in [1, 17], and window_digit reads 0 above bit 255) |
| `g1.rs:285:63: replace << with >> in window` | E: window(n) only picks the bucket width; msm gives the same sum for any width ≥ 1 (each mutant here still yields a width in [1, 17], and window_digit reads 0 above bit 255) |
| `g1.rs:285:69: replace + with * in window` | E: window(n) only picks the bucket width; msm gives the same sum for any width ≥ 1 (each mutant here still yields a width in [1, 17], and window_digit reads 0 above bit 255) |
| `g1.rs:285:69: replace + with - in window` | E: window(n) only picks the bucket width; msm gives the same sum for any width ≥ 1 (each mutant here still yields a width in [1, 17], and window_digit reads 0 above bit 255) |
| `g1.rs:286:17: replace < with <= in window` | E: window(n) only picks the bucket width; msm gives the same sum for any width ≥ 1 (each mutant here still yields a width in [1, 17], and window_digit reads 0 above bit 255) |
| `g1.rs:286:17: replace < with == in window` | E: window(n) only picks the bucket width; msm gives the same sum for any width ≥ 1 (each mutant here still yields a width in [1, 17], and window_digit reads 0 above bit 255) |
| `g1.rs:286:17: replace < with > in window` | E: window(n) only picks the bucket width; msm gives the same sum for any width ≥ 1 (each mutant here still yields a width in [1, 17], and window_digit reads 0 above bit 255) |
| `g1.rs:311:29: replace < with <= in msm` | E: n = min(\|points\|, \|scalars\|) is the same for equal lengths; extra windows above bit 255 have digit 0 and leave the accumulator at the identity |
| `g1.rs:313:27: replace + with * in msm` | E: n = min(\|points\|, \|scalars\|) is the same for equal lengths; extra windows above bit 255 have digit 0 and leave the accumulator at the identity |
| `g1.rs:313:31: replace - with + in msm` | E: n = min(\|points\|, \|scalars\|) is the same for equal lengths; extra windows above bit 255 have digit 0 and leave the accumulator at the identity |
| `g1.rs:313:31: replace - with / in msm` | E: n = min(\|points\|, \|scalars\|) is the same for equal lengths; extra windows above bit 255 have digit 0 and leave the accumulator at the identity |
| `g1.rs:313:36: replace / with * in msm` | E: n = min(\|points\|, \|scalars\|) is the same for equal lengths; extra windows above bit 255 have digit 0 and leave the accumulator at the identity |
| `g1.rs:326:17: replace < with <= in msm` | E: one extra bucket (index 2^c) is allocated; digits are below 2^c, so it stays the identity and adds nothing to the running sum |
| `pairing.rs:66:31: replace \|\| with && in g2_decode` | T |
| `pairing.rs:66:57: replace \|\| with && in g2_decode` | P: g2_decode_spec (lean/Refines/JamBls12381/Codec.lean); a test needs a G2 point with y.c0, y.c1 or x.c1 below 2^381 - p, which the SRS points do not have |
| `pairing.rs:66:83: replace \|\| with && in g2_decode` | P: g2_decode_spec (lean/Refines/JamBls12381/Codec.lean); a test needs a G2 point with y.c0, y.c1 or x.c1 below 2^381 - p, which the SRS points do not have |
| `pairing.rs:127:14: replace \|\| with && in miller` | T |

### jam-codec

| mutant | outcome |
|---|---|
| `lib.rs:106:5: replace eq_at -> bool with true` | E: decode_nat's two canonicity checks each reject exactly the non-canonical inputs, so weakening eq_at changes nothing (brute-forced over all inputs up to 3 octets; docs/jam-codec.md) |
| `lib.rs:107:13: replace < with == in eq_at` | E: decode_nat's two canonicity checks each reject exactly the non-canonical inputs, so weakening eq_at changes nothing (brute-forced over all inputs up to 3 octets; docs/jam-codec.md) |
| `lib.rs:107:13: replace < with > in eq_at` | E: decode_nat's two canonicity checks each reject exactly the non-canonical inputs, so weakening eq_at changes nothing (brute-forced over all inputs up to 3 octets; docs/jam-codec.md) |
| `lib.rs:148:27: replace \|\| with && in decode_nat` | E: decode_nat's two canonicity checks each reject exactly the non-canonical inputs, so weakening either changes nothing (brute-forced over all inputs up to 3 octets; docs/jam-codec.md) |
| `lib.rs:174:25: replace < with <= in hash_lt` | E: that line runs only where a[i] ≠ b[i], where < and <= agree (docs/jam-codec.md) |
| `lib.rs:634:9: replace <impl Encode for AvailAssignment>::encode with ()` | T |
| `lib.rs:983:12: replace > with >= in fixed_at` | T |
| `lib.rs:983:41: replace < with <= in fixed_at` | T |
| `lib.rs:1287:12: replace > with == in bits_at` | T |
| `lib.rs:1287:12: replace > with >= in bits_at` | T |
| `lib.rs:1287:23: replace \|\| with && in bits_at` | T |
| `lib.rs:1287:35: replace - with + in bits_at` | T |

### jam-collections

| mutant | outcome |
|---|---|
| `lib.rs:47:28: replace < with <= in <impl Key for [u8; 32]>::key_cmp` | E: the comparison runs only where the octets differ, where < and <= agree |
| `lib.rs:326:9: replace SortedSet<K>::is_empty -> bool with true` | T |

### jam-crypto-field

| mutant | outcome |
|---|---|
| `fq.rs:137:5: replace from_be_checked -> Option<Fq> with None` | T |
| `fq.rs:159:5: replace is_canonical -> bool with true` | T |
| `limbs.rs:139:14: replace + with * in red_row` | P: red_row_spec (lean/Refines/JamCryptoField/Limbs.lean) |
| `limbs.rs:139:14: replace + with - in red_row` | P: red_row_spec (lean/Refines/JamCryptoField/Limbs.lean) |
| `mont.rs:137:39: replace % with + in limbs_to_le` | T |
| `mont.rs:167:13: replace < with <= in ts_order` | E: for a square, Tonelli–Shanks finds i < m and u = 1 within s rounds, so the loop bounds and the e = 0 branch (m = i + 1) never change the result |
| `mont.rs:204:13: replace < with <= in sqrt_ts` | E: for a square, Tonelli–Shanks finds i < m and u = 1 within s rounds, so the loop bounds and the e = 0 branch (m = i + 1) never change the result |
| `mont.rs:209:23: replace > with >= in sqrt_ts` | E: for a square, Tonelli–Shanks finds i < m and u = 1 within s rounds, so the loop bounds and the e = 0 branch (m = i + 1) never change the result |
| `mont.rs:209:27: replace + with * in sqrt_ts` | E: for a square, Tonelli–Shanks finds i < m and u = 1 within s rounds, so the loop bounds and the e = 0 branch (m = i + 1) never change the result |
| `mont.rs:209:27: replace + with - in sqrt_ts` | E: for a square, Tonelli–Shanks finds i < m and u = 1 within s rounds, so the loop bounds and the e = 0 branch (m = i + 1) never change the result |
| `mont.rs:215:11: replace += with *= in sqrt_ts` | E: for a square, Tonelli–Shanks finds i < m and u = 1 within s rounds, so the loop bounds and the e = 0 branch (m = i + 1) never change the result |
| `mont.rs:235:18: replace * with + in inv_euclid` | T |
| `mont.rs:235:40: replace + with * in inv_euclid` | E: Euclid on (p, a) ends within the Lamé bound (about 1.44·log2 p + 2 steps) and the fuel these mutants give (2·log2 p − 4, 8·log2 p, or one more step) stays above it for every modulus in use; steps after the remainder reaches 0 are skipped |
| `mont.rs:235:40: replace + with - in inv_euclid` | E: Euclid on (p, a) ends within the Lamé bound (about 1.44·log2 p + 2 steps) and the fuel these mutants give (2·log2 p − 4, 8·log2 p, or one more step) stays above it for every modulus in use; steps after the remainder reaches 0 are skipped |
| `mont.rs:241:13: replace < with <= in inv_euclid` | E: Euclid on (p, a) ends within the Lamé bound (about 1.44·log2 p + 2 steps) and the fuel these mutants give (2·log2 p − 4, 8·log2 p, or one more step) stays above it for every modulus in use; steps after the remainder reaches 0 are skipped |

### jam-disputes

| mutant | outcome |
|---|---|
| `lib.rs:156:25: replace + with - in verdict_outcome` | T |
| `lib.rs:156:30: replace * with + in verdict_outcome` | T |
| `lib.rs:156:41: replace / with % in verdict_outcome` | T |
| `lib.rs:156:41: replace / with * in verdict_outcome` | T |
| `lib.rs:228:46: replace + with - in check_verdict` | P: check_verdict_spec (lean/Refines/JamDisputes/Basic.lean) |
| `lib.rs:228:51: replace * with + in check_verdict` | P: check_verdict_spec (lean/Refines/JamDisputes/Basic.lean) |
| `lib.rs:228:71: replace / with % in check_verdict` | P: check_verdict_spec (lean/Refines/JamDisputes/Basic.lean) |
| `lib.rs:228:71: replace / with * in check_verdict` | P: check_verdict_spec (lean/Refines/JamDisputes/Basic.lean) |
| `lib.rs:313:33: replace == with != in verdicts` | P: verdicts_spec (lean/Refines/JamDisputes/Basic.lean) |
| `lib.rs:446:11: replace += with *= in has_fault` | P: has_fault_loop_spec (lean/Refines/JamDisputes/Main.lean) |
| `lib.rs:446:11: replace += with -= in has_fault` | P: has_fault_loop_spec (lean/Refines/JamDisputes/Main.lean) |
| `lib.rs:532:25: replace > with >= in disputes_transition` | P: disputes_transition_spec (lean/Refines/JamDisputes/Main.lean) |
| `lib.rs:535:25: replace > with >= in disputes_transition` | P: disputes_transition_spec (lean/Refines/JamDisputes/Main.lean) |
| `lib.rs:538:23: replace > with >= in disputes_transition` | P: disputes_transition_spec (lean/Refines/JamDisputes/Main.lean) |

### jam-ed25519

| mutant | outcome |
|---|---|
| `edwards.rs:43:5: replace valid -> bool with true` | T |
| `edwards.rs:100:9: replace && with \|\| in eq` | T |
| `field.rs:60:5: replace is_zero -> bool with false` | T |

### jam-hash

| mutant | outcome |
|---|---|
| `blake2b.rs:36:14: replace \| with ^ in rotr` | E: the two operands have no set bit in common (shifted words / disjoint octets), so \| and ^ agree |
| `blake2b.rs:56:22: replace \| with ^ in word` | E: the two operands have no set bit in common (shifted words / disjoint octets), so \| and ^ agree |
| `blake2b.rs:57:22: replace \| with ^ in word` | E: the two operands have no set bit in common (shifted words / disjoint octets), so \| and ^ agree |
| `blake2b.rs:58:22: replace \| with ^ in word` | E: the two operands have no set bit in common (shifted words / disjoint octets), so \| and ^ agree |
| `blake2b.rs:59:22: replace \| with ^ in word` | E: the two operands have no set bit in common (shifted words / disjoint octets), so \| and ^ agree |
| `blake2b.rs:60:22: replace \| with ^ in word` | E: the two operands have no set bit in common (shifted words / disjoint octets), so \| and ^ agree |
| `blake2b.rs:61:22: replace \| with ^ in word` | E: the two operands have no set bit in common (shifted words / disjoint octets), so \| and ^ agree |
| `blake2b.rs:62:14: replace \| with ^ in word` | E: the two operands have no set bit in common (shifted words / disjoint octets), so \| and ^ agree |
| `blake2b.rs:144:25: replace ^ with \| in hash256` | E: the operands have no set bit in common (rotated halves, disjoint octets, IV ^ parameter block), so \| and ^ agree |
| `keccak.rs:50:18: replace \| with ^ in rotl` | E: the operands have no set bit in common (rotated halves, disjoint octets, IV ^ parameter block), so \| and ^ agree |
| `keccak.rs:95:19: replace % with + in chi` | E: with x = i + 5 instead of i mod 5, (x + 1) mod 5 and (x + 2) mod 5 are unchanged |
| `keccak.rs:125:22: replace \| with ^ in lane` | E: the operands have no set bit in common (disjoint octets of a lane), so \| and ^ agree |
| `keccak.rs:126:22: replace \| with ^ in lane` | E: the operands have no set bit in common (disjoint octets of a lane), so \| and ^ agree |
| `keccak.rs:127:22: replace \| with ^ in lane` | E: the operands have no set bit in common (disjoint octets of a lane), so \| and ^ agree |
| `keccak.rs:128:22: replace \| with ^ in lane` | E: the operands have no set bit in common (disjoint octets of a lane), so \| and ^ agree |
| `keccak.rs:129:22: replace \| with ^ in lane` | E: the operands have no set bit in common (disjoint octets of a lane), so \| and ^ agree |
| `keccak.rs:130:22: replace \| with ^ in lane` | E: the operands have no set bit in common (rotated halves, disjoint octets, IV ^ parameter block), so \| and ^ agree |
| `keccak.rs:131:14: replace \| with ^ in lane` | E: the operands have no set bit in common (rotated halves, disjoint octets, IV ^ parameter block), so \| and ^ agree |
| `keccak.rs:138:14: replace ^= with \|= in absorb` | T |
| `keccak.rs:146:5: replace full_block -> [u8; RATE] with [0; RATE]` | T |
| `keccak.rs:146:5: replace full_block -> [u8; RATE] with [1; RATE]` | T |
| `keccak.rs:148:13: replace < with <= in full_block` | T |
| `keccak.rs:148:13: replace < with == in full_block` | T |
| `keccak.rs:148:13: replace < with > in full_block` | T |
| `keccak.rs:149:23: replace + with * in full_block` | T |
| `keccak.rs:149:23: replace + with - in full_block` | T |
| `keccak.rs:150:11: replace += with *= in full_block` | T |
| `keccak.rs:150:11: replace += with -= in full_block` | T |
| `keccak.rs:159:26: replace - with + in last_block` | T |
| `keccak.rs:176:13: replace < with > in sponge256` | T |
| `keccak.rs:177:38: replace * with + in sponge256` | T |
| `keccak.rs:177:38: replace * with / in sponge256` | T |
| `keccak.rs:179:11: replace += with *= in sponge256` | T |
| `keccak.rs:179:11: replace += with -= in sponge256` | T |
| `keccak.rs:202:9: replace <impl Keccak256 for Keccak>::keccak256 -> [u8; 32] with [0; 32]` | T |
| `keccak.rs:202:9: replace <impl Keccak256 for Keccak>::keccak256 -> [u8; 32] with [1; 32]` | T |
| `sha512.rs:48:14: replace \| with ^ in rotr` | E: the operands have no set bit in common (rotated halves, disjoint octets, IV ^ parameter block), so \| and ^ agree |
| `sha512.rs:56:22: replace \| with ^ in word` | E: the operands have no set bit in common (rotated halves, disjoint octets, IV ^ parameter block), so \| and ^ agree |
| `sha512.rs:57:22: replace \| with ^ in word` | E: the operands have no set bit in common (rotated halves, disjoint octets, IV ^ parameter block), so \| and ^ agree |
| `sha512.rs:58:22: replace \| with ^ in word` | E: the operands have no set bit in common (rotated halves, disjoint octets, IV ^ parameter block), so \| and ^ agree |
| `sha512.rs:59:22: replace \| with ^ in word` | E: the operands have no set bit in common (rotated halves, disjoint octets, IV ^ parameter block), so \| and ^ agree |
| `sha512.rs:60:22: replace \| with ^ in word` | E: the operands have no set bit in common (rotated halves, disjoint octets, IV ^ parameter block), so \| and ^ agree |
| `sha512.rs:61:22: replace \| with ^ in word` | E: the operands have no set bit in common (rotated halves, disjoint octets, IV ^ parameter block), so \| and ^ agree |
| `sha512.rs:62:14: replace \| with ^ in word` | E: the operands have no set bit in common (rotated halves, disjoint octets, IV ^ parameter block), so \| and ^ agree |
| `sha512.rs:91:25: replace ^ with \| in round` | E: Ch's two terms are disjoint (e and ¬e), and Maj = (a∧b)⊕(a∧c)⊕(b∧c) = (a∧b)∨(a∧c)∨(b∧c) |
| `sha512.rs:98:26: replace ^ with \| in round` | E: Ch's two terms are disjoint (e and ¬e), and Maj = (a∧b)⊕(a∧c)⊕(b∧c) = (a∧b)∨(a∧c)∨(b∧c) |
| `sha512.rs:98:39: replace ^ with \| in round` | E: Ch's two terms are disjoint (e and ¬e), and Maj = (a∧b)⊕(a∧c)⊕(b∧c) = (a∧b)∨(a∧c)∨(b∧c) |
| `sha512.rs:155:20: replace + with - in tail` | T |
| `sha512.rs:155:31: replace >> with << in tail` | E: hi = \|msg\| >> 61 is 0 for every slice (\|msg\| < 2^61), so the shift amount of its octets never matters |
| `sha512.rs:155:37: replace * with + in tail` | E: hi = \|msg\| >> 61 is 0 for every slice (\|msg\| < 2^61), so the shift amount of its octets never matters |
| `shake.rs:15:22: replace \| with ^ in lane` | E: the operands have no set bit in common (disjoint octets of a lane), so \| and ^ agree |
| `shake.rs:16:22: replace \| with ^ in lane` | E: the operands have no set bit in common (disjoint octets of a lane), so \| and ^ agree |
| `shake.rs:17:22: replace \| with ^ in lane` | E: the operands have no set bit in common (disjoint octets of a lane), so \| and ^ agree |
| `shake.rs:18:22: replace \| with ^ in lane` | E: the operands have no set bit in common (disjoint octets of a lane), so \| and ^ agree |
| `shake.rs:19:22: replace \| with ^ in lane` | E: the operands have no set bit in common (rotated halves, disjoint octets, IV ^ parameter block), so \| and ^ agree |
| `shake.rs:20:22: replace \| with ^ in lane` | E: the operands have no set bit in common (rotated halves, disjoint octets, IV ^ parameter block), so \| and ^ agree |
| `shake.rs:21:14: replace \| with ^ in lane` | E: the operands have no set bit in common (rotated halves, disjoint octets, IV ^ parameter block), so \| and ^ agree |
| `shake.rs:73:23: replace % with + in shake128` | E: these squeeze more blocks than ⌈n / RATE⌉, but output stops at n octets |
| `shake.rs:73:39: replace / with * in shake128` | E: these squeeze more blocks than ⌈n / RATE⌉, but output stops at n octets |
| `shake.rs:73:57: replace / with * in shake128` | E: these squeeze more blocks than ⌈n / RATE⌉, but output stops at n octets |
| `shake.rs:76:13: replace < with <= in shake128` | E: one more squeeze block or permutation after the last octet; output stops at n octets |
| `shake.rs:78:17: replace < with <= in shake128` | T |
| `shake.rs:84:22: replace < with <= in shake128` | E: one more squeeze block or permutation after the last octet; output stops at n octets |
| `shake.rs:84:22: replace < with == in shake128` | T |
| `shake.rs:84:22: replace < with > in shake128` | T |

### jam-history

| mutant | outcome |
|---|---|
| `lib.rs:172:47: replace - with + in merkle_node` | E: fuel only bounds the recursion, whose depth (⌈log2 n⌉) is below the fuel either way |
| `lib.rs:172:47: replace - with / in merkle_node` | E: the first argument is fuel, which only bounds the recursion; its depth (⌈log2 n⌉) stays below every fuel these give (n ± 1 or n / 1 for n ≥ 2) |
| `lib.rs:173:47: replace - with + in merkle_node` | E: the first argument is fuel, which only bounds the recursion; its depth (⌈log2 n⌉) stays below every fuel these give (n ± 1 or n / 1 for n ≥ 2) |
| `lib.rs:173:47: replace - with / in merkle_node` | E: the first argument is fuel, which only bounds the recursion; its depth (⌈log2 n⌉) stays below every fuel these give (n ± 1 or n / 1 for n ≥ 2) |
| `lib.rs:194:44: replace - with + in merkle_root` | E: the first argument is fuel, which only bounds the recursion; its depth (⌈log2 n⌉) stays below every fuel these give (n ± 1 or n / 1 for n ≥ 2) |
| `lib.rs:194:44: replace - with / in merkle_root` | E: the first argument is fuel, which only bounds the recursion; its depth (⌈log2 n⌉) stays below every fuel these give (n ± 1 or n / 1 for n ≥ 2) |
| `lib.rs:195:44: replace - with + in merkle_root` | E: the first argument is fuel, which only bounds the recursion; its depth (⌈log2 n⌉) stays below every fuel these give (n ± 1 or n / 1 for n ≥ 2) |
| `lib.rs:195:44: replace - with / in merkle_root` | E: the first argument is fuel, which only bounds the recursion; its depth (⌈log2 n⌉) stays below every fuel these give (n ± 1 or n / 1 for n ≥ 2) |
| `lib.rs:210:15: replace % with + in acc_output_item` | T |
| `lib.rs:211:21: replace % with + in acc_output_item` | E: (x + 256) as u8 = x mod 256, and x = s / 256^k < 2^24 cannot overflow |
| `lib.rs:212:23: replace % with + in acc_output_item` | E: (x + 256) as u8 = x mod 256, and x = s / 256^k < 2^24 cannot overflow |
| `lib.rs:213:26: replace % with + in acc_output_item` | E: (x + 256) as u8 = x mod 256, and x = s / 256^k < 2^24 cannot overflow |
| `lib.rs:290:24: replace > with >= in keep_last` | E: at len = room both branches start at index 0 |

### jam-preimages

| mutant | outcome |
|---|---|
| `lib.rs:32:28: replace < with <= in bytes_lt` | T |
| `lib.rs:73:25: replace - with + in data_fits` | T |
| `lib.rs:76:11: replace += with *= in data_fits` | T |

### jam-pvm

| mutant | outcome |
|---|---|
| `alu.rs:181:15: replace < with <= in max` | E: max/min of equal operands is either operand |
| `alu.rs:190:10: replace < with <= in max_u` | E: max/min of equal operands is either operand |
| `alu.rs:199:15: replace < with <= in min` | E: max/min of equal operands is either operand |
| `alu.rs:208:10: replace < with <= in min_u` | E: max/min of equal operands is either operand |
| `blob.rs:195:13: replace > with >= in parse_jam_blob` | P: parse_jam_blob_spec (lean/Refines/JamPvm/Init.lean) |
| `blob.rs:195:41: replace < with <= in parse_jam_blob` | P: parse_jam_blob_spec (lean/Refines/JamPvm/Init.lean) |
| `blob.rs:203:22: replace < with <= in parse_jam_blob` | P: parse_jam_blob_spec (lean/Refines/JamPvm/Init.lean) |
| `blob.rs:208:22: replace < with <= in parse_jam_blob` | P: parse_jam_blob_spec (lean/Refines/JamPvm/Init.lean) |
| `blob.rs:233:18: replace - with + in parse_std` | P: parse_std_spec (lean/Refines/JamPvm/Init.lean) |
| `blob.rs:233:18: replace - with / in parse_std` | P: parse_std_spec (lean/Refines/JamPvm/Init.lean) |
| `blob.rs:233:33: replace < with <= in parse_std` | P: parse_std_spec (lean/Refines/JamPvm/Init.lean) |
| `blob.rs:279:10: replace * with + in standard_init_into` | P: standard_init_into_spec (lean/Refines/JamPvm/Init.lean) |
| `blob.rs:279:10: replace * with / in standard_init_into` | P: standard_init_into_spec (lean/Refines/JamPvm/Init.lean) |
| `blob.rs:279:59: replace * with + in standard_init_into` | P: standard_init_into_spec (lean/Refines/JamPvm/Init.lean) |
| `blob.rs:279:59: replace * with / in standard_init_into` | P: standard_init_into_spec (lean/Refines/JamPvm/Init.lean) |
| `blob.rs:279:96: replace > with == in standard_init_into` | P: standard_init_into_spec (lean/Refines/JamPvm/Init.lean) |
| `blob.rs:279:96: replace > with >= in standard_init_into` | P: standard_init_into_spec (lean/Refines/JamPvm/Init.lean) |
| `control.rs:49:13: replace < with <= in follows_terminator` | P: follows_terminator_spec (lean/Refines/JamPvm/Control.lean) |
| `control.rs:76:19: replace > with >= in is_block_start_int` | E: b = usize::MAX lies beyond any code, so is_block_start is false there too |
| `control.rs:91:22: replace < with <= in block_start_of` | E: at i = \|c\| both branches start the walk at \|c\| |
| `decode.rs:24:10: replace < with <= in min4` | E: min(4, 4) is 4 either way |
| `exec.rs:64:42: replace != with == in reg_imm_branch_cond` | T |
| `exec.rs:65:43: replace < with <= in reg_imm_branch_cond` | T |
| `exec.rs:65:43: replace < with == in reg_imm_branch_cond` | T |
| `exec.rs:66:43: replace <= with > in reg_imm_branch_cond` | T |
| `exec.rs:67:43: replace >= with < in reg_imm_branch_cond` | T |
| `exec.rs:68:43: replace > with < in reg_imm_branch_cond` | T |
| `exec.rs:68:43: replace > with == in reg_imm_branch_cond` | T |
| `exec.rs:68:43: replace > with >= in reg_imm_branch_cond` | T |
| `exec.rs:69:48: replace < with <= in reg_imm_branch_cond` | T |
| `exec.rs:70:48: replace <= with > in reg_imm_branch_cond` | T |
| `exec.rs:71:48: replace >= with < in reg_imm_branch_cond` | T |
| `exec.rs:72:48: replace > with < in reg_imm_branch_cond` | T |
| `exec.rs:72:48: replace > with == in reg_imm_branch_cond` | T |
| `exec.rs:72:48: replace > with >= in reg_imm_branch_cond` | T |
| `exec.rs:81:39: replace == with != in two_reg_branch_cond` | T |
| `exec.rs:82:39: replace != with == in two_reg_branch_cond` | T |
| `exec.rs:83:40: replace < with <= in two_reg_branch_cond` | T |
| `exec.rs:83:40: replace < with == in two_reg_branch_cond` | T |
| `exec.rs:83:40: replace < with > in two_reg_branch_cond` | T |
| `exec.rs:84:45: replace < with <= in two_reg_branch_cond` | T |
| `exec.rs:84:45: replace < with == in two_reg_branch_cond` | T |
| `exec.rs:84:45: replace < with > in two_reg_branch_cond` | T |
| `exec.rs:162:9: delete match arm Status::Host(_) in continues_or_host` | T |
| `gas.rs:214:7: replace \| with ^ in set1` | E: the first operand is 0, and 0 ^ a = 0 \| a (docs/jam-pvm.md, gas) |
| `gas.rs:219:8: replace \| with ^ in set2` | E: the first operand is 0, and 0 ^ a = 0 \| a (docs/jam-pvm.md, gas) |
| `gas.rs:224:9: replace \| with ^ in set3` | E: the first operand is 0, and 0 ^ a = 0 \| a (docs/jam-pvm.md, gas) |
| `gas.rs:288:13: delete match arm RegImmOffsetOp::LoadImmJump in dst` | E: load_imm_jump is a terminator, so no later instruction of the block reads the buffer's registers (docs/jam-pvm.md, gas) |
| `gas.rs:310:9: delete match arm Instr::TwoReg(_, d, a) in regs_ad` | P: unreachable, as 𝔓_S cells occur only in three-register rows (jam-lean costRow_overlapShift_format); gas proofs (docs/jam-pvm.md, gas) |
| `gas.rs:551:25: delete - in eval_cost` | P: unreachable, as 𝔟 cells occur only for instructions with a static target (jam-lean branchTarget?_of_branch); gas proofs (docs/jam-pvm.md, gas) |
| `gas.rs:606:10: replace < with <= in dep_done` | P: unreachable, as dependencies point to earlier entries (jam-lean Sim.Inv.deps); gas proofs (docs/jam-pvm.md, gas) |
| `gas.rs:849:20: replace match guard x.start_slots > 0 with true in after_decode` | P: transition_spec; no program found with more than 5 entries ready in one cycle (3,000 random blocks; docs/jam-pvm.md, gas) |
| `gas.rs:849:34: replace > with >= in after_decode` | P: transition_spec; no program found with more than 5 entries ready in one cycle (3,000 random blocks; docs/jam-pvm.md, gas) |
| `gas.rs:868:16: replace > with >= in run_loop` | E: the fuel never runs out from x^init (jam-lean run_fuel_eq), so more fuel, or one more step at 0, changes nothing (docs/jam-pvm.md, gas) |
| `gas.rs:874:22: replace -= with += in run_loop` | E: the fuel never runs out from x^init (jam-lean run_fuel_eq), so more fuel, or one more step at 0, changes nothing (docs/jam-pvm.md, gas) |
| `gas.rs:874:22: replace -= with /= in run_loop` | E: the fuel never runs out from x^init (jam-lean run_fuel_eq), so more fuel, or one more step at 0, changes nothing (docs/jam-pvm.md, gas) |
| `gas.rs:910:23: replace < with <= in block_cost_opt` | E: both give 1 for c ≤ 1 (docs/jam-pvm.md, gas) |
| `gas.rs:910:23: replace < with == in block_cost_opt` | P: block_cost_opt_spec; differs only if the simulation ends by cycle 3, which no block found does (docs/jam-pvm.md, gas) |
| `memory.rs:312:26: replace < with <= in Memory::memory_exception` | E: offsets advance as d + 4096j with d = 4096 − start mod 4096, so k = 2^32 is reached only for a page-aligned start, whose address was already checked at k = 0 (docs/jam-pvm.md) |
| `operands.rs:34:10: replace < with <= in zeta` | E: at i = \|code\| the second clause off < \|code\| − i = 0 fails, giving the same default |
| `operands.rs:46:10: replace < with <= in mask_ext` | E: at i = \|code\| the second clause off < \|code\| − i = 0 fails, giving the same default |
| `operands.rs:58:13: replace < with <= in skip` | E: the extra round j = 24 returns 24 whether or not the mask bit is set, which is what the loop exit returns |
| `psi_m.rs:30:10: replace > with >= in range_readable` | E: at a = 2^32 the second clause n > 2^32 − a = 0 already rejects every n ≥ 1, and n = 0 returned earlier (docs/jam-pvm.md) |

### jam-recomp-arm64

| mutant | outcome |
|---|---|
| `compile.rs:153:13: delete match arm RegImmOffsetOp::LoadImmJump in resolve` | P: compile_spec (lean/Refines/JamRecompArm64/CompileSpec.lean), with the templates' end-to-end proof templateOK_of_alu_mem_ctl (lean-isa/RecompArm64/EndToEnd.lean) |
| `compile.rs:156:9: delete match arm Instr::TwoRegOffset(_, _, _, x) in resolve` | P: compile_spec (lean/Refines/JamRecompArm64/CompileSpec.lean), with the templates' end-to-end proof templateOK_of_alu_mem_ctl (lean-isa/RecompArm64/EndToEnd.lean) |
| `compile.rs:255:13: replace < with <= in emit_all` | P: compile_spec (lean/Refines/JamRecompArm64/CompileSpec.lean), with the templates' end-to-end proof templateOK_of_alu_mem_ctl (lean-isa/RecompArm64/EndToEnd.lean) |
| `compile.rs:261:13: replace < with <= in emit_all` | P: compile_spec (lean/Refines/JamRecompArm64/CompileSpec.lean), with the templates' end-to-end proof templateOK_of_alu_mem_ctl (lean-isa/RecompArm64/EndToEnd.lean) |
| `compile.rs:268:13: replace < with > in emit_all` | P: compile_spec (lean/Refines/JamRecompArm64/CompileSpec.lean), with the templates' end-to-end proof templateOK_of_alu_mem_ctl (lean-isa/RecompArm64/EndToEnd.lean) |
| `encode.rs:737:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:738:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:739:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:740:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:741:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:742:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:743:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:756:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:757:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:758:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:759:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:760:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:761:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:762:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:763:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:776:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:777:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:778:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:779:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:780:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:781:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:782:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:783:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:795:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:796:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:797:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:798:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:799:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:800:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:801:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:805:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:806:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:807:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:808:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:809:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:819:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:820:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:821:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:822:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:823:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:834:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:835:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:836:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:837:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:838:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:839:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:843:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:844:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:845:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:846:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:847:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:848:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:849:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:853:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:854:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:855:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:856:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:860:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:861:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:862:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:863:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:864:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:868:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:869:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:870:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:871:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:872:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:883:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:884:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:885:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:886:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:887:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:888:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:889:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:899:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:900:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:901:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:902:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:903:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:915:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:916:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:917:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:918:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:919:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:920:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:921:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:932:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:933:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:934:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:935:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:936:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:937:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:947:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:948:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:949:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:950:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:951:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:952:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:964:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:965:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:966:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:967:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:968:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:969:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:970:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:971:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:972:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:974:54: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:974:72: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:975:59: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:975:80: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:983:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:984:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:985:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:986:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:989:31: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:989:53: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:989:71: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:991:53: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:999:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:1000:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:1001:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:1002:17: replace \| with ^ in encode` | E: encode ORs fields that occupy disjoint bit ranges (each immediate is a width-checked newtype, registers are 5 bits, flags 1 bit), so \| and ^ agree |
| `encode.rs:1042:5: replace b_short -> Option<Inst> with None` | T |
| `encode.rs:1050:5: replace bcond_short -> Option<Inst> with None` | T |
| `encode.rs:1058:5: replace cbz_short -> Option<Inst> with None` | T |
| `templates/alu.rs:85:5: replace sext32_tail with ()` | P: alu_templateOK (lean-isa/RecompArm64/Templates/AluRust.lean), the ALU templates as the Rust emits them; the native tests run no two-register-immediate row |
| `templates/alu.rs:231:5: replace popcount_x13 with ()` | P: alu_templateOK (lean-isa/RecompArm64/Templates/AluRust.lean), the ALU templates as the Rust emits them; the native tests run no two-register-immediate row |
| `templates/alu.rs:300:9: delete match arm TwoRegImmOp::AddImm32 in imm_map` | P: alu_templateOK (lean-isa/RecompArm64/Templates/AluRust.lean), the ALU templates as the Rust emits them; the native tests run no two-register-immediate row |
| `templates/alu.rs:301:9: delete match arm TwoRegImmOp::AndImm in imm_map` | P: alu_templateOK (lean-isa/RecompArm64/Templates/AluRust.lean), the ALU templates as the Rust emits them; the native tests run no two-register-immediate row |
| `templates/alu.rs:302:9: delete match arm TwoRegImmOp::XorImm in imm_map` | P: alu_templateOK (lean-isa/RecompArm64/Templates/AluRust.lean), the ALU templates as the Rust emits them; the native tests run no two-register-immediate row |
| `templates/alu.rs:303:9: delete match arm TwoRegImmOp::OrImm in imm_map` | P: alu_templateOK (lean-isa/RecompArm64/Templates/AluRust.lean), the ALU templates as the Rust emits them; the native tests run no two-register-immediate row |
| `templates/alu.rs:304:9: delete match arm TwoRegImmOp::MulImm32 in imm_map` | P: alu_templateOK (lean-isa/RecompArm64/Templates/AluRust.lean), the ALU templates as the Rust emits them; the native tests run no two-register-immediate row |
| `templates/alu.rs:305:9: delete match arm TwoRegImmOp::SetLtUImm in imm_map` | P: alu_templateOK (lean-isa/RecompArm64/Templates/AluRust.lean), the ALU templates as the Rust emits them; the native tests run no two-register-immediate row |
| `templates/alu.rs:306:9: delete match arm TwoRegImmOp::SetLtSImm in imm_map` | P: alu_templateOK (lean-isa/RecompArm64/Templates/AluRust.lean), the ALU templates as the Rust emits them; the native tests run no two-register-immediate row |
| `templates/alu.rs:307:9: delete match arm TwoRegImmOp::ShloLImm32 in imm_map` | P: alu_templateOK (lean-isa/RecompArm64/Templates/AluRust.lean), the ALU templates as the Rust emits them; the native tests run no two-register-immediate row |
| `templates/alu.rs:308:9: delete match arm TwoRegImmOp::ShloRImm32 in imm_map` | P: alu_templateOK (lean-isa/RecompArm64/Templates/AluRust.lean), the ALU templates as the Rust emits them; the native tests run no two-register-immediate row |
| `templates/alu.rs:309:9: delete match arm TwoRegImmOp::SharRImm32 in imm_map` | P: alu_templateOK (lean-isa/RecompArm64/Templates/AluRust.lean), the ALU templates as the Rust emits them; the native tests run no two-register-immediate row |
| `templates/alu.rs:310:9: delete match arm TwoRegImmOp::NegAddImm32 in imm_map` | P: alu_templateOK (lean-isa/RecompArm64/Templates/AluRust.lean), the ALU templates as the Rust emits them; the native tests run no two-register-immediate row |
| `templates/alu.rs:311:9: delete match arm TwoRegImmOp::SetGtUImm in imm_map` | P: alu_templateOK (lean-isa/RecompArm64/Templates/AluRust.lean), the ALU templates as the Rust emits them; the native tests run no two-register-immediate row |
| `templates/alu.rs:312:9: delete match arm TwoRegImmOp::SetGtSImm in imm_map` | P: alu_templateOK (lean-isa/RecompArm64/Templates/AluRust.lean), the ALU templates as the Rust emits them; the native tests run no two-register-immediate row |
| `templates/alu.rs:313:9: delete match arm TwoRegImmOp::ShloLImmAlt32 in imm_map` | P: alu_templateOK (lean-isa/RecompArm64/Templates/AluRust.lean), the ALU templates as the Rust emits them; the native tests run no two-register-immediate row |
| `templates/alu.rs:314:9: delete match arm TwoRegImmOp::ShloRImmAlt32 in imm_map` | P: alu_templateOK (lean-isa/RecompArm64/Templates/AluRust.lean), the ALU templates as the Rust emits them; the native tests run no two-register-immediate row |
| `templates/alu.rs:315:9: delete match arm TwoRegImmOp::SharRImmAlt32 in imm_map` | P: alu_templateOK (lean-isa/RecompArm64/Templates/AluRust.lean), the ALU templates as the Rust emits them; the native tests run no two-register-immediate row |
| `templates/alu.rs:316:9: delete match arm TwoRegImmOp::CmovIzImm in imm_map` | P: alu_templateOK (lean-isa/RecompArm64/Templates/AluRust.lean), the ALU templates as the Rust emits them; the native tests run no two-register-immediate row |
| `templates/alu.rs:317:9: delete match arm TwoRegImmOp::CmovNzImm in imm_map` | P: alu_templateOK (lean-isa/RecompArm64/Templates/AluRust.lean), the ALU templates as the Rust emits them; the native tests run no two-register-immediate row |
| `templates/alu.rs:319:9: delete match arm TwoRegImmOp::MulImm64 in imm_map` | P: alu_templateOK (lean-isa/RecompArm64/Templates/AluRust.lean), the ALU templates as the Rust emits them; the native tests run no two-register-immediate row |
| `templates/alu.rs:320:9: delete match arm TwoRegImmOp::ShloLImm64 in imm_map` | P: alu_templateOK (lean-isa/RecompArm64/Templates/AluRust.lean), the ALU templates as the Rust emits them; the native tests run no two-register-immediate row |
| `templates/alu.rs:321:9: delete match arm TwoRegImmOp::ShloRImm64 in imm_map` | P: alu_templateOK (lean-isa/RecompArm64/Templates/AluRust.lean), the ALU templates as the Rust emits them; the native tests run no two-register-immediate row |
| `templates/alu.rs:322:9: delete match arm TwoRegImmOp::SharRImm64 in imm_map` | P: alu_templateOK (lean-isa/RecompArm64/Templates/AluRust.lean), the ALU templates as the Rust emits them; the native tests run no two-register-immediate row |
| `templates/alu.rs:324:9: delete match arm TwoRegImmOp::ShloLImmAlt64 in imm_map` | P: alu_templateOK (lean-isa/RecompArm64/Templates/AluRust.lean), the ALU templates as the Rust emits them; the native tests run no two-register-immediate row |
| `templates/alu.rs:325:9: delete match arm TwoRegImmOp::ShloRImmAlt64 in imm_map` | P: alu_templateOK (lean-isa/RecompArm64/Templates/AluRust.lean), the ALU templates as the Rust emits them; the native tests run no two-register-immediate row |
| `templates/alu.rs:326:9: delete match arm TwoRegImmOp::SharRImmAlt64 in imm_map` | P: alu_templateOK (lean-isa/RecompArm64/Templates/AluRust.lean), the ALU templates as the Rust emits them; the native tests run no two-register-immediate row |
| `templates/alu.rs:327:9: delete match arm TwoRegImmOp::RotR64Imm in imm_map` | P: alu_templateOK (lean-isa/RecompArm64/Templates/AluRust.lean), the ALU templates as the Rust emits them; the native tests run no two-register-immediate row |
| `templates/alu.rs:328:9: delete match arm TwoRegImmOp::RotR64ImmAlt in imm_map` | P: alu_templateOK (lean-isa/RecompArm64/Templates/AluRust.lean), the ALU templates as the Rust emits them; the native tests run no two-register-immediate row |
| `templates/alu.rs:329:9: delete match arm TwoRegImmOp::RotR32Imm in imm_map` | P: alu_templateOK (lean-isa/RecompArm64/Templates/AluRust.lean), the ALU templates as the Rust emits them; the native tests run no two-register-immediate row |
| `templates/alu.rs:330:9: delete match arm TwoRegImmOp::RotR32ImmAlt in imm_map` | P: alu_templateOK (lean-isa/RecompArm64/Templates/AluRust.lean), the ALU templates as the Rust emits them; the native tests run no two-register-immediate row |
| `templates/alu.rs:341:9: delete match arm Instr::TwoReg(op, d, a) in body` | P: alu_templateOK (lean-isa/RecompArm64/Templates/AluRust.lean), the ALU templates as the Rust emits them; the native tests run no two-register-immediate row |
| `templates/alu.rs:355:9: delete match arm Instr::RegExtImm(RegExtImmOp::LoadImm64, a, x) in body` | P: alu_templateOK (lean-isa/RecompArm64/Templates/AluRust.lean), the ALU templates as the Rust emits them; the native tests run no two-register-immediate row |
| `templates/control.rs:243:46: replace >> with << in emit_djump` | P: templateOK_of_alu_mem_ctl (lean-isa/RecompArm64/EndToEnd.lean) via the control and misc templates (Templates/ControlOK.lean, Templates/MiscRust.lean) |
| `templates/mem.rs:57:5: replace two_imm_width -> usize with 1` | P: mem_templateOK_closed (lean-isa/RecompArm64/Templates/MemLink.lean) |
| `templates/mem.rs:269:9: delete match arm 1 in slow_index` | P: mem_templateOK_closed (lean-isa/RecompArm64/Templates/MemLink.lean) |
| `templates/misc.rs:31:5: replace len -> usize with 0` | P: templateOK_of_alu_mem_ctl (lean-isa/RecompArm64/EndToEnd.lean) via the control and misc templates (Templates/ControlOK.lean, Templates/MiscRust.lean) |
| `templates/misc.rs:36:5: replace emit -> Vec<Inst> with vec![]` | P: templateOK_of_alu_mem_ctl (lean-isa/RecompArm64/EndToEnd.lean) via the control and misc templates (Templates/ControlOK.lean, Templates/MiscRust.lean) |
| `templates/misc.rs:66:5: replace jump_len -> usize with 1` | P: templateOK_of_alu_mem_ctl (lean-isa/RecompArm64/EndToEnd.lean) via the control and misc templates (Templates/ControlOK.lean, Templates/MiscRust.lean) |
| `templates/misc.rs:91:12: replace * with / in charge_len` | P: charge_ok (lean-isa/RecompArm64/Templates/MiscCharge.lean) and the MiscRust link (lean-isa/RecompArm64/Templates/MiscRust.lean) |
| `templates/misc.rs:101:49: replace >> with << in emit_charge` | P: charge_ok (lean-isa/RecompArm64/Templates/MiscCharge.lean) and the MiscRust link (lean-isa/RecompArm64/Templates/MiscRust.lean) |
| `templates/misc.rs:102:49: replace >> with << in emit_charge` | P: charge_ok (lean-isa/RecompArm64/Templates/MiscCharge.lean) and the MiscRust link (lean-isa/RecompArm64/Templates/MiscRust.lean) |
| `templates/misc.rs:103:49: replace >> with << in emit_charge` | P: charge_ok (lean-isa/RecompArm64/Templates/MiscCharge.lean) and the MiscRust link (lean-isa/RecompArm64/Templates/MiscRust.lean) |
| `templates/misc.rs:137:49: replace >> with << in emit_charge` | P: charge_ok (lean-isa/RecompArm64/Templates/MiscCharge.lean) and the MiscRust link (lean-isa/RecompArm64/Templates/MiscRust.lean) |
| `templates/misc.rs:138:53: replace * with / in emit_charge` | P: charge_ok (lean-isa/RecompArm64/Templates/MiscCharge.lean) and the MiscRust link (lean-isa/RecompArm64/Templates/MiscRust.lean) |

### jam-recomp-native

| mutant | outcome |
|---|---|
| `lib.rs:64:5: replace exit_addr -> u64 with 0` | A: exit_addr's value is checked by nothing. Native code returns through X24, which the trampoline sets itself (tramp_enter proves X24 = entry + EXIT_OFFSET); exit_addr() only feeds place_code's check that the exit lies outside the code. A wrong value changes no result, but the proved model's exit address (Layout.exitAddr) would then differ from the real one. The crate is trusted and proved at binary level (proved_in), and was out of this session's scope |
| `lib.rs:64:5: replace exit_addr -> u64 with 1` | A: exit_addr's value is checked by nothing. Native code returns through X24, which the trampoline sets itself (tramp_enter proves X24 = entry + EXIT_OFFSET); exit_addr() only feeds place_code's check that the exit lies outside the code. A wrong value changes no result, but the proved model's exit address (Layout.exitAddr) would then differ from the real one. The crate is trusted and proved at binary level (proved_in), and was out of this session's scope |
| `lib.rs:64:49: replace + with * in exit_addr` | A: exit_addr's value is checked by nothing. Native code returns through X24, which the trampoline sets itself (tramp_enter proves X24 = entry + EXIT_OFFSET); exit_addr() only feeds place_code's check that the exit lies outside the code. A wrong value changes no result, but the proved model's exit address (Layout.exitAddr) would then differ from the real one. The crate is trusted and proved at binary level (proved_in), and was out of this session's scope |
| `lib.rs:64:49: replace + with - in exit_addr` | A: exit_addr's value is checked by nothing. Native code returns through X24, which the trampoline sets itself (tramp_enter proves X24 = entry + EXIT_OFFSET); exit_addr() only feeds place_code's check that the exit lies outside the code. A wrong value changes no result, but the proved model's exit address (Layout.exitAddr) would then differ from the real one. The crate is trusted and proved at binary level (proved_in), and was out of this session's scope |
| `lib.rs:179:9: replace <impl Drop for ExecBuf>::drop with ()` | E for results: without munmap the executable mapping leaks; nothing a test can observe |

### jam-recomp-rt

| mutant | outcome |
|---|---|
| `host_loop.rs:36:14: replace < with <= in entry` | P: entry_spec (lean/Refines/JamRecompRt/HostLoop.lean) |
| `host_loop.rs:51:9: delete match arm 0 in decode_status` | P: decode_status_spec (lean/Refines/JamRecompRt/HostLoop.lean); native code never exits with status 0 (continue) |
| `place.rs:14:36: replace << with >>` | P: place_code_spec, fits_spec (lean/Refines/JamRecompRt/Place.lean) |
| `place.rs:66:21: replace * with + in bases_ok` | P: place_code_spec (lean/Refines/JamRecompRt/Place.lean), whose layout checks bases_ok establishes |

### jam-reports

| mutant | outcome |
|---|---|
| `assign.rs:30:5: replace null_ed_key -> Hash with Default::default()` | P: null_ed_key_spec (lean/Refines/JamReports/Assign.lean) |
| `assign.rs:51:13: replace < with <= in thirds` | P: thirds_spec (lean/Refines/JamReports/Assign.lean) |
| `assign.rs:99:33: replace - with + in prior_assignments` | P: prior_assignments_spec (lean/Refines/JamReports/Assign.lean) |
| `assign.rs:99:33: replace - with / in prior_assignments` | P: prior_assignments_spec (lean/Refines/JamReports/Assign.lean) |
| `assign.rs:101:22: replace == with != in prior_assignments` | P: prior_assignments_spec (lean/Refines/JamReports/Assign.lean) |
| `checks.rs:59:70: replace * with + in sums` | P: sums_spec (lean/Refines/JamReports/Checks.lean) |
| `checks.rs:59:70: replace * with / in sums` | P: sums_spec (lean/Refines/JamReports/Checks.lean) |
| `checks.rs:74:13: replace > with >= in check_report_shape` | P: check_report_shape_spec (lean/Refines/JamReports/Checks.lean) |
| `checks.rs:78:35: replace + with * in check_report_shape` | P: check_report_shape_spec (lean/Refines/JamReports/Checks.lean) |
| `checks.rs:78:62: replace > with >= in check_report_shape` | P: check_report_shape_spec (lean/Refines/JamReports/Checks.lean) |
| `checks.rs:87:19: replace > with >= in check_report_load` | P: check_report_load_spec (lean/Refines/JamReports/Checks.lean) |
| `checks.rs:90:18: replace > with >= in check_report_load` | P: check_report_load_spec (lean/Refines/JamReports/Checks.lean) |
| `checks.rs:97:18: replace > with >= in check_report_load` | P: check_report_load_spec (lean/Refines/JamReports/Checks.lean) |
| `checks.rs:100:14: replace > with >= in check_report_load` | P: check_report_load_spec (lean/Refines/JamReports/Checks.lean) |
| `checks.rs:103:16: replace > with >= in check_report_load` | P: check_report_load_spec (lean/Refines/JamReports/Checks.lean) |
| `checks.rs:106:29: replace > with >= in check_report_load` | P: check_report_load_spec (lean/Refines/JamReports/Checks.lean) |
| `checks.rs:109:24: replace > with >= in check_report_load` | P: check_report_load_spec (lean/Refines/JamReports/Checks.lean) |
| `lib.rs:108:5: replace guarantee_message -> Vec<u8> with vec![0]` | P: guarantee_message_spec (lean/Refines/JamReports/Guarantee.lean) |
| `lib.rs:108:5: replace guarantee_message -> Vec<u8> with vec![1]` | P: guarantee_message_spec (lean/Refines/JamReports/Guarantee.lean) |
| `lib.rs:108:5: replace guarantee_message -> Vec<u8> with vec![]` | P: guarantee_message_spec (lean/Refines/JamReports/Guarantee.lean) |
| `lib.rs:167:26: replace < with <= in check_credentials` | P: check_credentials_loop_spec (lean/Refines/JamReports/Guarantee.lean) |
| `lib.rs:212:28: replace - with / in check_guarantee` | P: check_guarantee_spec (lean/Refines/JamReports/Guarantee.lean) |
| `lib.rs:213:16: replace > with >= in check_guarantee` | P: check_guarantee_spec (lean/Refines/JamReports/Guarantee.lean) |
| `lib.rs:226:28: replace < with <= in check_service` | P: check_service_spec (lean/Refines/JamReports/Pass.lean) |
| `lib.rs:262:10: replace < with <= in authorized` | P: authorized_spec (lean/Refines/JamReports/Pass.lean) |
| `lib.rs:271:10: replace < with <= in core_free` | P: core_free_spec (lean/Refines/JamReports/Pass.lean) |
| `lib.rs:321:39: replace > with >= in first_pass` | P: first_pass_loop_spec (lean/Refines/JamReports/Pass.lean) |
| `lib.rs:425:90: replace < with <= in second_pass` | P: second_pass_loop_spec (lean/Refines/JamReports/Pass2.lean) |
| `lib.rs:501:14: replace < with <= in post_rho` | P: post_rho_loop_spec (lean/Refines/JamReports/Main.lean) |

### jam-ring

| mutant | outcome |
|---|---|
| `curve.rs:50:5: replace on_curve -> bool with true` | P: on_curve_spec (lean/Refines/JamRing/Curve.lean) |
| `curve.rs:85:5: replace is_zero_e -> bool with true` | P: is_zero_e_spec (lean/Refines/JamRing/Curve.lean) |
| `curve.rs:85:23: replace && with \|\| in is_zero_e` | P: is_zero_e_spec (lean/Refines/JamRing/Curve.lean) |
| `curve.rs:85:45: replace && with \|\| in is_zero_e` | P: is_zero_e_spec (lean/Refines/JamRing/Curve.lean) |
| `curve.rs:115:5: replace digit -> u64 with 0` | P: digit_spec (lean/Refines/JamRing/Curve.lean) |
| `curve.rs:124:13: replace < with <= in smul_w` | P: smul_w_spec (lean/Refines/JamRing/Curve.lean) |
| `curve.rs:129:37: replace / with % in smul_w` | P: smul_w_spec (lean/Refines/JamRing/Curve.lean) |
| `curve.rs:132:13: replace < with == in smul_w` | P: smul_w_spec (lean/Refines/JamRing/Curve.lean) |
| `curve.rs:132:13: replace < with > in smul_w` | P: smul_w_spec (lean/Refines/JamRing/Curve.lean) |
| `curve.rs:135:15: replace != with == in smul_w` | P: smul_w_spec (lean/Refines/JamRing/Curve.lean) |
| `curve.rs:145:5: replace in_subgroup -> bool with true` | P: in_subgroup_spec (lean/Refines/JamRing/Curve.lean) |
| `curve.rs:182:29: replace && with \|\| in decode` | P: decode_spec (lean/Refines/JamRing/Curve.lean) |
| `field.rs:37:14: replace < with <= in sqrt` | P: sqrt_spec (lean/Refines/JamRing/Field.lean) |
| `field.rs:37:18: replace + with * in sqrt` | P: sqrt_spec (lean/Refines/JamRing/Field.lean) |
| `field.rs:37:18: replace + with - in sqrt` | P: sqrt_spec (lean/Refines/JamRing/Field.lean) |
| `field.rs:42:21: replace < with <= in sqrt` | P: sqrt_spec (lean/Refines/JamRing/Field.lean) |
| `field.rs:49:18: replace < with <= in sqrt` | P: sqrt_spec (lean/Refines/JamRing/Field.lean) |
| `field.rs:87:13: replace < with <= in batch_inv` | P: batch_inv_spec (lean/Refines/JamRing/Field.lean) |
| `ntt.rs:53:13: replace < with <= in ntt` | P: ntt_spec (lean/Refines/JamRing/Ntt.lean) |
| `ntt.rs:55:14: replace < with <= in ntt` | P: ntt_spec (lean/Refines/JamRing/Ntt.lean) |
| `ntt.rs:55:14: replace < with > in ntt` | P: ntt_spec (lean/Refines/JamRing/Ntt.lean) |
| `ntt.rs:55:23: replace < with <= in ntt` | P: ntt_spec (lean/Refines/JamRing/Ntt.lean) |
| `ntt.rs:64:17: replace < with <= in ntt` | P: ntt_spec (lean/Refines/JamRing/Ntt.lean) |
| `ntt.rs:70:17: replace < with <= in ntt` | P: ntt_spec (lean/Refines/JamRing/Ntt.lean) |
| `root.rs:20:26: replace + with * in next_pow2` | E: the loop needs ⌈log2 m⌉ ≤ ⌊log2 m⌋ + 1 doublings; 2·⌊log2 m⌋ rounds still allow that many for every m (m ≤ 3 checked by hand) |
| `root.rs:22:13: replace < with <= in next_pow2` | T |
| `root.rs:33:17: replace + with - in domain_size` | T |
| `root.rs:72:28: replace < with <= in points_column` | P: points_column_spec (lean/Refines/JamRing/Root.lean) |
| `root.rs:152:21: replace < with <= in root_with` | P: root_with_spec (lean/Refines/JamRing/Root.lean) |
| `root.rs:161:5: replace root -> Vec<u8> with vec![]` | T |
| `srs.rs:30:12: replace < with <= in parse` | P: srs_parse_spec (lean/Refines/JamRing/Srs.lean); the tests reject truncations but none sits exactly on these length bounds |
| `srs.rs:35:12: replace < with <= in parse` | P: srs_parse_spec (lean/Refines/JamRing/Srs.lean); the tests reject truncations but none sits exactly on these length bounds |
| `srs.rs:35:12: replace < with == in parse` | P: srs_parse_spec (lean/Refines/JamRing/Srs.lean); the tests reject truncations but none sits exactly on these length bounds |
| `srs.rs:35:17: replace \|\| with && in parse` | P: srs_parse_spec (lean/Refines/JamRing/Srs.lean); the tests reject truncations but none sits exactly on these length bounds |
| `srs.rs:35:23: replace > with == in parse` | P: srs_parse_spec (lean/Refines/JamRing/Srs.lean); the tests reject truncations but none sits exactly on these length bounds |
| `srs.rs:35:23: replace > with >= in parse` | P: srs_parse_spec (lean/Refines/JamRing/Srs.lean); the tests reject truncations but none sits exactly on these length bounds |
| `srs.rs:35:31: replace - with + in parse` | P: srs_parse_spec (lean/Refines/JamRing/Srs.lean); the tests reject truncations but none sits exactly on these length bounds |
| `srs.rs:35:37: replace / with * in parse` | P: srs_parse_spec (lean/Refines/JamRing/Srs.lean); the tests reject truncations but none sits exactly on these length bounds |
| `srs.rs:39:21: replace < with <= in parse` | P: srs_parse_spec (lean/Refines/JamRing/Srs.lean); the tests reject truncations but none sits exactly on these length bounds |
| `srs.rs:39:21: replace < with == in parse` | P: srs_parse_spec (lean/Refines/JamRing/Srs.lean); the tests reject truncations but none sits exactly on these length bounds |
| `srs.rs:39:21: replace < with > in parse` | P: srs_parse_spec (lean/Refines/JamRing/Srs.lean); the tests reject truncations but none sits exactly on these length bounds |
| `verify.rs:41:24: replace >> with << in separate` | E: octet extraction of the transcript length l < 2^24: the top octet is 0 under each variant, and (x + 256) as u8 = x mod 256 |
| `verify.rs:41:31: replace % with + in separate` | E: octet extraction of the transcript length l < 2^24: the top octet is 0 under each variant, and (x + 256) as u8 = x mod 256 |
| `verify.rs:41:31: replace % with / in separate` | E: octet extraction of the transcript length l < 2^24: the top octet is 0 under each variant, and (x + 256) as u8 = x mod 256 |
| `verify.rs:42:24: replace >> with << in separate` | E: octet extraction of the transcript length l < 2^24: the top octet is 0 under each variant, and (x + 256) as u8 = x mod 256 |
| `verify.rs:42:31: replace % with + in separate` | E: octet extraction of the transcript length l < 2^24: the top octet is 0 under each variant, and (x + 256) as u8 = x mod 256 |
| `verify.rs:42:31: replace % with / in separate` | E: octet extraction of the transcript length l < 2^24: the top octet is 0 under each variant, and (x + 256) as u8 = x mod 256 |
| `verify.rs:43:30: replace % with + in separate` | E: octet extraction of the transcript length l < 2^24: the top octet is 0 under each variant, and (x + 256) as u8 = x mod 256 |
| `verify.rs:44:23: replace % with + in separate` | E: octet extraction of the transcript length l < 2^24: the top octet is 0 under each variant, and (x + 256) as u8 = x mod 256 |
| `verify.rs:161:26: replace < with <= in combine` | P: combine_spec (lean/Refines/JamRing/VerifyCheck.lean) |
| `verify.rs:161:26: replace < with == in combine` | P: combine_spec (lean/Refines/JamRing/VerifyCheck.lean) |
| `verify.rs:161:26: replace < with > in combine` | P: combine_spec (lean/Refines/JamRing/VerifyCheck.lean) |
| `verify.rs:220:24: replace < with <= in dot` | P: dot_spec (lean/Refines/JamRing/Verify.lean) |
| `verify.rs:220:24: replace < with == in dot` | P: dot_spec (lean/Refines/JamRing/Verify.lean) |
| `verify.rs:220:24: replace < with > in dot` | P: dot_spec (lean/Refines/JamRing/Verify.lean) |
| `verify.rs:434:21: replace < with <= in verify081` | P: verify081_spec (lean/Refines/JamRing/VerifyCheck.lean) |
| `verify.rs:442:5: replace verify -> bool with true` | T |

### jam-safrole

| mutant | outcome |
|---|---|
| `lib.rs:215:17: replace > with >= in hash_lt` | P: hash_lt_spec (lean/Refines/JamSafrole/Basic.lean) |
| `lib.rs:287:13: replace < with <= in take_tickets` | P: take_tickets_spec (lean/Refines/JamSafrole/Tickets.lean) |
| `lib.rs:354:19: replace % with + in fallback_keys` | E: octet extraction of the slot index i < E < 2^24: (x + 256) as u8 = x mod 256, and the top octet is 0 under each variant |
| `lib.rs:355:25: replace % with + in fallback_keys` | E: octet extraction of the slot index i < E < 2^24: (x + 256) as u8 = x mod 256, and the top octet is 0 under each variant |
| `lib.rs:356:19: replace / with * in fallback_keys` | E: octet extraction of the slot index i < E < 2^24: (x + 256) as u8 = x mod 256, and the top octet is 0 under each variant |
| `lib.rs:356:27: replace % with + in fallback_keys` | E: octet extraction of the slot index i < E < 2^24: (x + 256) as u8 = x mod 256, and the top octet is 0 under each variant |
| `lib.rs:356:27: replace % with / in fallback_keys` | E: octet extraction of the slot index i < E < 2^24: (x + 256) as u8 = x mod 256, and the top octet is 0 under each variant |

### jam-shuffle

| mutant | outcome |
|---|---|
| `lib.rs:57:21: replace % with + in seq_from_hash` | E: octet extraction of q = i / 8 < 2^24 (sequences are far shorter than 2^27): (x + 256) as u8 = x mod 256, and the top octet is 0 under each variant |
| `lib.rs:58:27: replace % with + in seq_from_hash` | E: octet extraction of q = i / 8 < 2^24 (sequences are far shorter than 2^27): (x + 256) as u8 = x mod 256, and the top octet is 0 under each variant |
| `lib.rs:59:29: replace % with + in seq_from_hash` | E: octet extraction of q = i / 8 < 2^24 (sequences are far shorter than 2^27): (x + 256) as u8 = x mod 256, and the top octet is 0 under each variant |
| `lib.rs:60:21: replace / with * in seq_from_hash` | E: octet extraction of q = i / 8 < 2^24 (sequences are far shorter than 2^27): (x + 256) as u8 = x mod 256, and the top octet is 0 under each variant |
| `lib.rs:60:32: replace % with + in seq_from_hash` | E: octet extraction of q = i / 8 < 2^24 (sequences are far shorter than 2^27): (x + 256) as u8 = x mod 256, and the top octet is 0 under each variant |
| `lib.rs:60:32: replace % with / in seq_from_hash` | E: octet extraction of q = i / 8 < 2^24 (sequences are far shorter than 2^27): (x + 256) as u8 = x mod 256, and the top octet is 0 under each variant |

### jam-statistics

| mutant | outcome |
|---|---|

### jam-trie

| mutant | outcome |
|---|---|
| `lib.rs:149:25: replace < with <= in key_lt` | E: the comparison runs only where the octets differ, where < and <= agree |

### jam-work

| mutant | outcome |
|---|---|
<!-- /TABLES -->
