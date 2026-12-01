# Handoff: crypto child (ring VRF chain)

Session: https://claude.ai/code/session_01FAPLsawXC5VgqRRuztgyLq (child of the project parent).
Updated: 2026-11-30 22:45 UTC.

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
  (6673). Open its PR (Claims) after #129 and #145 merge, merging main first; send its statement to the parent first.

- 2026-12-01 00:43: #191 MERGED (squash ea027602). Crypto lane done (#144, #145, #191). Watching main CI on ea027602; asked parent for next work.
- 2026-12-01 00:21: #145 MERGED (squash 10d5ea8a). PR #191 OPEN (claude/safrole-instances 7187f83d = instances + domain change on main 10d5ea8a; local 7592 clean). Merge on green after notifications; watch main CI.
- (earlier) #145 head c9ebf19d (fast-forward incl. main 8fb8f53d), local clean (7541); CI running, subscribed. Merge on green (parent: domain issue doesn't block #145).
- Domain change (parent-approved, build after #145): local branch si-prep in /home/user/pr2, a61bea2c on top of 657e0b83 (cherry-pick of c594f575 on c9ebf19d). Ring gains `dom`; theorems at JAM.cryptoFor s dom with DomOK (257 ≤ dom ≤ 2^16); Spec.Instances.domainSize_bounds (+tiny/fuzz/full); _crypto corollaries at 2048. Full build+AxiomCheck clean (7581). After #145 merges: rebase on main, extract, force-with-lease claude/safrole-instances, open PR (Claims: closed theorems fix dom = ringDomainOf; block-import adds ringFits to ParamsOK).
- Lane status 21:56: #129 MERGED; #123, #173 still open, so #145 still waits. Next check: send_later
  trig_01FUBkoge7aYpot6vt5p45cP (22:58 UTC).

## Piece A: block-import stages before guarantees (parent assignment, 2026-11-30)
- PR #181 OPEN (`claude/block-stages-pre`, head 0b9040ea, merged block-import-fn 760d1d8f), worktree /home/user/pr1. Local build+AxiomCheck clean (7435). Asked parent: who merges #181 (it targets block-import-fn), OK on aggregator import line.
  PR goes against block-import-fn (or main once that lands), with a Claims section.
- New files: `lean/Spec/BlockImportStages.lean` (`state_safrole`, by rfl; parent approved, option (a)),
  `lean/Refines/JamBlock/StagesPre.lean`: `disputes_stage_spec`, `safrole_stage_spec`,
  `seal_stage_spec`, `assurances_stage_spec`, all compiling. Plus one import line in
  `Refines/JamBlock.lean` (coverage), and README rows.
- Statements approved by parent: seal `hu` (seal_valid's hlen restated); assurances `hκ : |κ'| < 2^32`
  (README: "to be derived: |κ'| ∈ 𝕍 ⊆ [6, 3C] ...", NOT a fixed V ≤ 1023); `RhoInv ρ‡` owed by
  the spine; BsVrfRefines shared by safrole and seal stages (say so in Claims).
- Parent 22:09: the block-import child reviews and merges #181 into its branch. The aggregator line and README rows are OK; no stage-level witnesses are needed.
- #181 MERGED into block-import-fn (22:16). Parent 22:18: leave the RhoInv export alone (block-import owns the spine and discharges it); any change to disputes_stage_spec comes as a request via the parent.
- Don't edit import.rs or the bridges; ask the block-import child via the parent.

m1–m5 all done (m3 on #145 and safrole-instances).
n1/n2/n4 docstrings went to the Safrole child (#129).

## Notes
- Lean tools: `~/.elan/bin`; Charon/Aeneas: `PATH=/home/user/jam-rs-verified/tools/bin:$PATH scripts/extract.sh`.
  Re-extraction may touch Generated/JamCodec/Types.lean (main's stale provenance); revert it, it is
  another child's fix.
- Stacked squash merges conflict on Cargo.toml members / Cargo.lock: take the union / main's lock + cargo metadata.

- extract.sh on safrole-instances regenerates Generated/JamCodec/Types.lean (#129's jam-codec edits vs main); that is #129's to fix. Don't commit it.
