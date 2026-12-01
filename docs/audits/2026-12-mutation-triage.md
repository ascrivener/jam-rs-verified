# Mutation triage, 2026-12

Every mutant that survived the full `cargo mutants` run of 2026-12-01, and what became of it.
The run is [46721530981](https://github.com/ascrivener/jam-rs-verified/actions/runs/46721530981),
dispatched from `claude/mutation-triage` (the workflow of #218) at `main` 252119d.

## How the run was made

- **Workflow** (`.github/workflows/mutants.yml`, #218): for each crate, cargo-mutants 27.1.0 runs
  the tests of the crate and of every workspace crate that depends on it. These are the only tests
  that can observe one of its mutants. Tests run under nextest in the `mutants` profile (opt-level
  1, overflow checks and debug assertions on), with a 120s test timeout and shards of 120 mutants.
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

1. **No survivor shows a theorem that fails to constrain what it should.** Every survivor that no
   test now catches is either equivalent (E) or inside a function whose refinement theorem
   determines its output (P). Each P theorem is a full functional statement: it equates the
   function with jam-lean's definition, or with an explicit value. Nothing went to Adam (A).
2. **The block-import and accumulation pipeline are checked by proofs only.** The P survivors are
   almost all in `jam-block/src/import.rs` (the stages of Υ), `jam-block/src/serialize.rs` and
   `jam-block/src/encode.rs` (state and extrinsic encodings), and `jam-accumulate`'s `psi_a.rs`,
   `seq.rs`, `delta.rs`, `outer.rs` and `stf.rs`. They include whole-function mutants such as
   `header_stage -> Ok(())` and `extrinsic_hash -> Default::default()`. Rust tests don't reach
   these paths: the v0.8.1 trace vectors that would (`jam-vectors/tests/traces.rs`) are `#[ignore]`d,
   because their pin is an open decision. The proofs `import_block_spec_*` and `psi_a_spec` and the
   per-stage `_spec` theorems still rule every one of these mutants out. Pinning the traces would
   give the pipeline test coverage independent of the proofs; that decision is Adam's.
3. **Gaps the tests had, now closed (T).** Recurring patterns:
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
4. **The workflow measured nothing before #218.** See "How the run was made".

<!-- COUNTS -->
## Counts

| crate | mutants | caught | timeout | unviable | missed | T | E | P | A |
|---|---|---|---|---|---|---|---|---|---|
| jam-account | 181 | 150 | 2 | 18 | 11 | 9 | 2 | 0 | 0 |
| jam-accumulate | 807 | 529 | 15 | 69 | 194 | 127 | 3 | 64 | 0 |
| jam-assurances | 98 | 85 | 5 | 5 | 3 | 2 | 1 | 0 | 0 |
| jam-authorization | 63 | 60 | 2 | 0 | 1 | 0 | 1 | 0 | 0 |
| jam-block | 306 | 128 | 6 | 28 | 144 | 4 | 1 | 139 | 0 |
| jam-bls12381 | 220 | 133 | 7 | 42 | 38 | 10 | 28 | 0 | 0 |
| jam-codec | 218 | 198 | 4 | 10 | 6 | 3 | 3 | 0 | 0 |
| jam-collections | 97 | 72 | 6 | 18 | 1 | 0 | 1 | 0 | 0 |
| jam-crypto-field | 390 | 329 | 17 | 29 | 15 | 4 | 9 | 2 | 0 |
| jam-disputes | 90 | 81 | 4 | 1 | 4 | 4 | 0 | 0 | 0 |
| jam-hash | 602 | 524 | 23 | 4 | 51 | 19 | 32 | 0 | 0 |
| jam-history | 70 | 68 | 1 | 0 | 1 | 0 | 1 | 0 | 0 |
| jam-preimages | 75 | 67 | 4 | 1 | 3 | 3 | 0 | 0 | 0 |
| jam-pvm | 288 | 277 | 3 | 0 | 8 | 4 | 4 | 0 | 0 |
| **all** | **3505** | **2701** | **99** | **225** | **480** | **189** | **86** | **205** | **0** |
<!-- /COUNTS -->

<!-- TABLES -->
## Every missed mutant

### jam-account

| mutant | outcome |
|---|---|
| `lib.rs:32:30: replace < with <= in <impl Key for Key27>::key_cmp` | E: the comparison runs only where the octets differ, where < and <= agree |
| `lib.rs:53:49: replace - with /` | T |
| `lib.rs:208:17: replace > with >= in write_footprint` | T |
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

### jam-block

| mutant | outcome |
|---|---|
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
| `import.rs:692:45: replace * with + in import_block` | P: import_block_spec (lean-isa/RecompArm64/BlockImport.lean) |
| `import.rs:692:45: replace * with / in import_block` | P: import_block_spec (lean-isa/RecompArm64/BlockImport.lean) |
| `serialize.rs:30:30: replace < with <= in <impl Key for Key31>::key_cmp` | E: the comparison runs only where the octets differ, where < and <= agree |
| `serialize.rs:85:34: replace - with + in key_of_preimage` | P: key_of_preimage_spec (lean/Refines/JamBlock/Serialize.lean) |
| `serialize.rs:85:34: replace - with / in key_of_preimage` | P: key_of_preimage_spec (lean/Refines/JamBlock/Serialize.lean) |
| `serialize.rs:196:5: replace encode_accumulated with ()` | T |
| `serialize.rs:197:13: replace < with > in encode_accumulated` | T |
| `serialize.rs:199:11: replace += with *= in encode_accumulated` | T |
| `serialize.rs:199:11: replace += with -= in encode_accumulated` | T |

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

### jam-codec

| mutant | outcome |
|---|---|
| `lib.rs:106:5: replace eq_at -> bool with true` | E: decode_nat's two canonicity checks each reject exactly the non-canonical inputs, so weakening eq_at changes nothing (brute-forced over all inputs up to 3 octets; docs/jam-codec.md) |
| `lib.rs:107:13: replace < with == in eq_at` | E: decode_nat's two canonicity checks each reject exactly the non-canonical inputs, so weakening eq_at changes nothing (brute-forced over all inputs up to 3 octets; docs/jam-codec.md) |
| `lib.rs:107:13: replace < with > in eq_at` | E: decode_nat's two canonicity checks each reject exactly the non-canonical inputs, so weakening eq_at changes nothing (brute-forced over all inputs up to 3 octets; docs/jam-codec.md) |
| `lib.rs:634:9: replace <impl Encode for AvailAssignment>::encode with ()` | T |
| `lib.rs:983:12: replace > with >= in fixed_at` | T |
| `lib.rs:983:41: replace < with <= in fixed_at` | T |

### jam-collections

| mutant | outcome |
|---|---|
| `lib.rs:47:28: replace < with <= in <impl Key for [u8; 32]>::key_cmp` | E: the comparison runs only where the octets differ, where < and <= agree |

### jam-crypto-field

| mutant | outcome |
|---|---|
| `fq.rs:137:5: replace from_be_checked -> Option<Fq> with None` | T |
| `fq.rs:159:5: replace is_canonical -> bool with true` | T |
| `limbs.rs:139:14: replace + with * in red_row` | P: red_row_spec fixes the returned top limb, (t + m·p) / 2^64 at weight 2^{64N}; no test reaches a row that carries into it |
| `limbs.rs:139:14: replace + with - in red_row` | P: red_row_spec fixes the returned top limb, (t + m·p) / 2^64 at weight 2^{64N}; no test reaches a row that carries into it |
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
| `shake.rs:19:22: replace \| with ^ in lane` | E: the operands have no set bit in common (rotated halves, disjoint octets, IV ^ parameter block), so \| and ^ agree |
| `shake.rs:20:22: replace \| with ^ in lane` | E: the operands have no set bit in common (rotated halves, disjoint octets, IV ^ parameter block), so \| and ^ agree |
| `shake.rs:21:14: replace \| with ^ in lane` | E: the operands have no set bit in common (rotated halves, disjoint octets, IV ^ parameter block), so \| and ^ agree |
| `shake.rs:73:23: replace % with + in shake128` | E: these squeeze more blocks than ⌈n / RATE⌉, but output stops at n octets |
| `shake.rs:73:39: replace / with * in shake128` | E: these squeeze more blocks than ⌈n / RATE⌉, but output stops at n octets |
| `shake.rs:73:57: replace / with * in shake128` | E: these squeeze more blocks than ⌈n / RATE⌉, but output stops at n octets |

### jam-history

| mutant | outcome |
|---|---|
| `lib.rs:172:47: replace - with + in merkle_node` | E: fuel only bounds the recursion, whose depth (⌈log2 n⌉) is below the fuel either way |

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
| `exec.rs:71:48: replace >= with < in reg_imm_branch_cond` | T |
| `exec.rs:72:48: replace > with < in reg_imm_branch_cond` | T |
| `exec.rs:72:48: replace > with == in reg_imm_branch_cond` | T |
| `exec.rs:72:48: replace > with >= in reg_imm_branch_cond` | T |
<!-- /TABLES -->
