# Handoff: crypto child (ring VRF chain)

Session: https://claude.ai/code/session_01FAPLsawXC5VgqRRuztgyLq (child of the project parent).
Updated: 2026-11-30 13:50 UTC.

## PR chain (merge in order; current merge rule: merge on green on own head, read notifications first)
- #115 `claude/crypto-bandersnatch`: MERGED.
- #143 `claude/crypto-oracle`: MERGED.
- #144 `claude/crypto-ring-root` (BLS12-381 + ring root): head 689ec9e, CI all green, draft.
  **On HOLD** (parent, 13:00: main red on "lean/Generated is up to date", JamCodec provenance;
  another child regenerates). On all-clear: merge main in if conflicted, mark ready
  (`gh api -X POST repos/ascrivener/jam-rs-verified/pulls/144/ccr/ready_for_review`), squash-merge,
  report, check main CI, retarget #145 to main.
- #145 `claude/crypto-bls12381` (ring verify), base `claude/crypto-ring-root`. m3 in progress
  locally (worktree /home/user/pr2, not pushed): jam_hash::{Sha512, Shake128}; Bridge/Shake128.lean
  keeps only the model instance; new `Refines.JamRing.ring_verify_proved`; Rust test
  `draft35_vectors_proved_hashes`; README/docs rows. Targeted lake build passes; full build +
  AxiomCheck pending.
- `claude/safrole-instances` (pushed, no PR): Vrf/Ring instances, vrf_refines, ring_refines,
  safrole_real, seal_valid_real (+ _model). TODO after #145's m3: switch to jam_hash traits, add
  `*_proved` corollaries (sha512_sha512Refines, shake_shake128Refines), then PR after #129 and #145.

## Audit items (crypto)
m1, m2, m4, m5 done (on #144/#145/#143). m3 = the jam_hash trait unification above.
n1/n2/n4 docstrings went to the Safrole child (#129).

## Notes
- Lean tools: `~/.elan/bin`; Charon/Aeneas: `PATH=/home/user/jam-rs-verified/tools/bin:$PATH scripts/extract.sh`.
  Re-extraction may touch Generated/JamCodec/Types.lean (main's stale provenance); revert it, it is
  another child's fix.
- Stacked squash merges conflict on Cargo.toml members / Cargo.lock: take the union / main's lock + cargo metadata.
