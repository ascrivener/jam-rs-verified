# Handoff: hash / header / block child (session_01FAPLsdjJKCH76bTWHrVZtu)

Updated 2026-11-30 23:45 UTC. This branch holds the note only. It is not meant to be merged.

## State
- Merged: #167, #126 (jam-trie → jam_hash), #136 (codec header), #139 (SHA-512 trait), #140 (SHAKE128).
- **#167 merged** as 674a1de (Header::hash, plus the Generated fix). Main green on it; the merge hold is lifted.
- **#138 Blake2b sweep** (claude/hash-blake2b-sweep @ 278d6c7). Option A, approved by the parent: after #159 merges,
  rebase onto main and migrate EVERY remaining jam_shuffle/jam_account Hasher use to the jam_hash::Blake2b256 trait
  path only, with statements otherwise unchanged, and add *_blake2b corollaries where a model witness exists.
  Start from the backup claude/hash-blake2b-sweep-accwrite @ ebcabf5, which already migrates host/accumulate.rs,
  acc_tests.rs and Refines/JamAccumulate/Accumulate.lean, plus `host_write_blake2b`.
- **Extrinsic PR** (backup claude/block-extrinsic-wip @ d0fea7d): Extrinsic/Block types and encoders,
  `extrinsic_hash<H>`, with Spec, Refines, Bridge, difftest and docs. When #117, #123 and #129 land, rebuild on main
  (drop the duplicates now on main, keep `#[derive(Clone, Copy)]` on ValidatorKeys, avoid the Bridge.preimage name
  clash with Bridge/JamStatistics.lean, which the WIP calls preimageItem), re-verify, then open the PR with a Claims section.
  Theorems: extrinsic_encode_refines (hyp ExtrinsicSorted), block_encode_refines, extrinsic_hash_spec,
  extrinsic_hash_blake2b; bridges extrinsic/block (injective under ExtrinsicSorted), preimageItem, ticketProof.
## Notes
- Use one worktree per branch. Share lean/.lake/packages by symlink to the main checkout's packages.
- GitHub: use `gh api` REST only. Merge with PUT pulls/N/merge, merge_method=squash, sha=<head>.
- Merge rule (parent, 2026-11-30 14:07): one PR at a time; read notifications immediately before merging; check main's CI after.
  A PR that edits any crate's .rs must merge main in and re-run scripts/extract.sh against current main just before
  merging, then commit any Generated diff. If main goes red: HOLD and tell the parent.
- 2026-11-30 15:17: #169 merged (35c7834) and bumped the jam-lean pin to de9fc64. On resuming Extrinsic or #138, merge main
  first; lake refetches jam-lean, so run the full build and AxiomCheck, plus extract.sh for .rs changes.
- 2026-11-30 16:45: **#170 CI incremental** (claude/ci-incremental, worktree /home/user/jrv-ci). Plan: let the cold run
  finish, push a no-op commit (non-Lean), measure, push a one-file Lean comment change, measure, revert it, put the numbers
  in the PR body, merge on green, report to the parent.
- 2026-11-30 16:55: Path-skip PR (the second CI PR, approved by Adam via the parent). The draft exists only uncommitted in
  /home/user/jrv-skip (branch claude/ci-path-skip on top of claude/ci-incremental). The auto-mode classifier denied the
  commit and push (Undermining Oversight), so I'm waiting for Adam's direct permission. The design is in my message to
  the parent: a `changes` job, scripts/ci-changes.py, fail-open conditions on lean, difftest-pvm and lean-isa.
- 2026-11-30 18:10: #170's cold run is green (lean job 64 min: lake build 14 min, interpreted difftest 49 min); the cache
  saved 214 MB. The no-op probe 4e09212 was pushed; the one-file probe comes next, then a revert. #117 merged; Extrinsic
  still waits on #123 and #129. Proposed to the parent: compile DiffTest as a lean_exe (waiting for an OK).
- 2026-11-30 18:50: Adam approved the path-skip PR directly. claude/ci-path-skip @ 32b53bc is pushed. Open the PR after #170 merges
  (rebase onto main), merge on green. The difftest-exe work is in /home/user/jrv-dt (uncommitted; Task-parallel exe plus ci.yml/README).
  #138's merge is committed as db915fc on claude/hash-blake2b-sweep-accwrite; the Lean build is running.
- 2026-11-30 19:45: #138 updated (00c6e6d; all of jam-accumulate migrated, 20 *_blake2b corollaries, PR body rewritten); CI running; merge
  on green, re-merging main if #129/#173/#123/#145 land first. claude/difftest-exe @ 65838bb is pushed (compiled, 4-task parallel; local 612 s
  vs 1692 s single-threaded); open its PR after #170. #170 is at f6f86ce (Mathlib kept out of the packages caches); redo the no-op and one-file probes.
- 2026-11-30 20:20: Parent's priority: extrinsic_hash (H_X) is the first Extrinsic deliverable. Statement sent to the parent and the
  signature to the block-import child (01FAPLsb97hZz9MEiMibsjTF); waiting on both replies. #170's one-file probe 6b359d6: lake build 10 s
  with a cache hit (restore 4 s); waiting for the difftest, then revert the probe line in lean/Spec/BlockEncode.lean, update the PR body, merge.
  #138 @ 54be539: CI running; merge on green.
- 2026-11-30 20:45: #129 merged. **#175 opened** (types only: jam_codec Extrinsic/Block + Encode impls; branch claude/codec-extrinsic-types,
  worktree /home/user/jrv-types): merge on green, next in the codec lane. Then the extrinsic_hash PR (statement approved; hfit stays as a
  physical-capacity row "to be derived from the block decoder") on top, then the full encode refinement from WIP d0fea7d. Block-import child
  (01FAPLsb97hZz9MEiMibsjTF) is stacking on #175 and was told to use jam_hash::Blake2b256 (#138 removes jam_account::Hasher). The davxy
  extrinsic/block vectors are v0.8.0 (assurance anchor), so they are unusable; use difftest instead. #170 @ ff152dd (probe reverted, main merged, numbers in body):
  merge on green. #138 @ f6ef88b (main merged for a README conflict with #129's safrole rows): merge on green.
  New lane rule (parent 20:21): a green PR may merge without re-merging main if there's no conflict and no dependency changed.
- 2026-11-30 21:50: **#170 merged** (518d610); main CI on it is running (all green so far). **#177 path-skip** opened (claude/ci-path-skip,
  worktree /home/user/jrv-skip): merge on green (Adam-approved). Then difftest-exe (claude/difftest-exe, /home/user/jrv-dt): rebase, PR, merge.
  #138 @ f6ef88b and #175 @ 9ef3703: only the lean job is left; merge each on green (one at a time).
  **Extrinsic/H_X PR** prepared at claude/block-extrinsic-hash 41993c4 (worktree /home/user/jrv-xh, stacked on #175; not pushed yet):
  extrinsic/block encoders + extrinsic_hash_spec/_blake2b. Local build OK, AxiomCheck 7274; difftest of the block tags running. The parent approved
  one PR for all of it, and the pub(crate) on jam-difftest/src/disputes.rs helpers. hfit (header + extrinsic) marked "to be derived from the block
  decoder once it exists (Adam 2026-11-30: derive first)". Ordering finding: jam-lean BlockImport.lean 113–134 computes H_X before any limit.
  ExtrinsicSorted: "undischarged until the block decoder establishes it". The limits corollaries were dropped (agreed with the parent).
  NEXT after the CI items: **block/header/extrinsic decoder** in jam-codec (canonical; encode∘decode = id on accepted input; derive hfit). Statement first.
  The parent moved me to keep-until-decoder.
- 2026-11-30 22:10: #175 merged (cb52a3f). **#182 opened** (claude/block-extrinsic-hash @ ba18965, worktree /home/user/jrv-xh): extrinsic/block
  encoders + H_X, with the Claims as above; merge on green per the lane rule. #138 re-merged with main for #175 (jam-codec dep): ec520ba, CI running.
  #177 @ f5c5a8d: only the lean job is left; merge on green, then difftest-exe. Then the decoder statement goes to the parent.
- 2026-11-30 22:45: **#177 merged** (260eec0). **#187 opened** (claude/difftest-exe @ 50e76d2, worktree /home/user/jrv-dt): compiled difftest;
  local 497,854 cases/0 failures in ~10 min; per-tag counts equal the case file's. Add CI timings to its body, then merge on green.
  #182 sample difftest passed (350/0). **Decoder statement sent to the parent** (T1 header exact; T2/T3 extrinsic/block with `.filter CoresFit`
  because WorkReport.core is u16 while jam-lean decodes `nat`; header hfit fully derived; extrinsic hfit residue `9·n ≤ Usize.max`). Waiting
  for answers on core (a: keep u16 + filter, recommended / b: widen to u64), the residue, and the PR split (header first, then extrinsic/block).
- 2026-11-30 23:45: **Decoder statement approved** (parent): core option (a) (keep u16, T2/T3 `.filter CoresFit`, plus companion
  `extrinsic_decode_rejects_wide`, a README divergence row with C ≤ 2^16, nothing in ParamsOK, flagged open in the PR, no upstream entry);
  the 9·n residue as a physical-capacity row "the encoded block is at most Usize.max / 9 octets", with the derivation in the docstring;
  two PRs in the codec lane after #182 (PR1 header: T1 + hfit; PR2 extrinsic/block: T2, T3, extrinsic hfit). Both list encode-then-decode
  completeness under "does not prove".
  **PR1 ready locally** (claude/codec-header-decode, worktree /home/user/jrv-dec, uncommitted): Rust `*_at` decoders + `decode_header`, 29 tests;
  lean/Spec/Decode.lean (at?_* lemmas, EncLen, encLen_header); lean/Refines/JamCodec/Decode.lean (T1 decode_header_spec, header_at_spec,
  decode_header_tiny, decode_header_encode_length, decode_header_hfit); difftest tag decode_header; README rows + docs. Full build,
  AxiomCheck and the difftest sample are running. Open the PR after #182 merges (re-run extract against main first).
  #138 re-merged main (9c03311; guarantees_blake2b needed #174's `()` anchor context); CI running. #187 is all green (510,335 cases,
  11 min); merge after comparing with main's interpreted count. **Finding sent to the parent:** jam-difftest's Lcg low bits cycle
  (`next() % 2` alternates), so `header` cases never have an epoch mark; 108 call sites. Recommended fix (a): mix the high bits in
  `next()`, in its own PR after #187. Waiting for the decision.
