# Handoff: crypto child (ring VRF chain)

Session: https://claude.ai/code/session_01FAPLsawXC5VgqRRuztgyLq (child of the project parent).
Updated: 2026-11-30 14:30 UTC.

## PR chain (merge in order; current merge rule: merge on green on own head, read notifications first)
- #115 `claude/crypto-bandersnatch`: MERGED.
- #143 `claude/crypto-oracle`: MERGED.
- #144 `claude/crypto-ring-root`: all-clear given 14:07. Main 674a1de merged in, extract clean, head
  f881407, CI running. Merge on green (read notifications first; mark ready via
  `gh api -X POST repos/ascrivener/jam-rs-verified/pulls/144/ccr/ready_for_review`; squash), report,
  check main CI. RULE (parent 14:07): before merging a PR that edits .rs, merge current main and
  re-run scripts/extract.sh, commit any Generated diff.
- #145 `claude/crypto-bls12381`: m3 pushed (20db9c5): jam_hash traits, `ring_verify_proved`.
  Full build + AxiomCheck clean locally. After #144: retarget to main, merge main, extract, merge on green.
- `claude/safrole-instances` (force-pushed c594f57, rebuilt on #145 + #129 head; no PR): instances
  via jam_hash traits; vrf/ring_refines, safrole_real, seal_valid_real (+_model), and
  vrf_refines_proved, ring_refines_proved, safrole_proved, seal_valid_proved. AxiomCheck clean
  (6673). Open its PR (Claims) after #129 and #145 merge, merging main first.

## Audit items (crypto)
m1–m5 all done (m3 on #145 and safrole-instances).
n1/n2/n4 docstrings went to the Safrole child (#129).

## Notes
- Lean tools: `~/.elan/bin`; Charon/Aeneas: `PATH=/home/user/jam-rs-verified/tools/bin:$PATH scripts/extract.sh`.
  Re-extraction may touch Generated/JamCodec/Types.lean (main's stale provenance); revert it, it is
  another child's fix.
- Stacked squash merges conflict on Cargo.toml members / Cargo.lock: take the union / main's lock + cargo metadata.
