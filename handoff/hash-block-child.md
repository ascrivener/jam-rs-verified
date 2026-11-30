# Handoff: hash / header / block child (session_01FAPLsdjJKCH76bTWHrVZtu)

Updated 2026-11-30 13:52 UTC. This branch holds the note only. It is not meant to be merged.

## State
- Merged: #126 (jam-trie → jam_hash), #136 (codec header), #139 (SHA-512 trait), #140 (SHAKE128).
- **#167 open** (claude/block-header-hash-v2 @ 5a251c8): `header_hash<H: Blake2b256>`, `header_hash_spec`,
  `header_hash_blake2b`, difftest tag `header_hash`. It also carries the one-line Generated/JamCodec/Types.lean
  Preimage line regen (the main-red fix). Local checks: build OK, AxiomCheck OK, 4000 difftest cases, 0 failures.
  Merge HOLD: wait for the parent's all-clear and all 7 required checks green.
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
