# Handoff: crypto child (ring VRF chain)

Session: https://claude.ai/code/session_01FAPLsawXC5VgqRRuztgyLq (child of the project parent).
Updated: 2026-11-30 20:25 UTC.

## PR chain (merge in order; current merge rule: merge on green on own head, read notifications first)
- #115 `claude/crypto-bandersnatch`: MERGED.
- #143 `claude/crypto-oracle`: MERGED.
- #144 `claude/crypto-ring-root`: MERGED 16:35, squash f43200e. Check main CI on f43200e; HOLD + tell parent if red.
- #145 `claude/crypto-bls12381` (ring verify + m3 `ring_verify_proved`): base retargeted to main.
  MERGE LANES (parent 16:21, 20:21): #145 merges LAST in the codec lane, after #123 and #173 (#117 merged).
  Don't chase main: merge main in only on conflict or a dependency change (jam-codec counts). On its turn:
  merge current main, run scripts/extract.sh (commit any Generated diff), push, CI green, read
  notifications, squash-merge. Local build on the new jam-lean pin (de9fc64) clean (6666).
- `claude/safrole-instances` (d6f7366d, clean on the new pin (6889); was force-pushed c594f57, rebuilt on #145 + #129 head; no PR): instances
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

- extract.sh on safrole-instances regenerates Generated/JamCodec/Types.lean (#129's jam-codec edits vs main); that is #129's to fix. Don't commit it.
