# Handoff: the safrole / disputes / history / serialize child (2026-11-30, updated late evening UTC)

Session `session_01FAPLsdpHi9zLB6aFuJQTt2`, a child of the parent session `session_01FAPLsdKXq86WuSpB5fCYVg`.

## Merge rules (the parent, Adam; as of 16:21 UTC)
- **Codec lane (parent, latest):** #129 merged (740d351). #123 and the hash child's types PR (Extrinsic/Block in jam-codec) run in parallel; whichever lands second re-merges main and re-extracts only if the first changed a crate it depends on (the types PR changes jam-codec, so if it lands first #123 re-extracts once more). Then #173, then #145. "Stop chasing main": merge main in only on a conflict or a dependency change (Lean-only main changes such as #171 don't need it).
- **Lanes.** The codec lane is serial: #117 (merged 7ec9f50) → #129 → #123 (#123 also after #159, which touches jam-accumulate) → then crypto's #145. #132 (history) is in the parallel lane and merges as soon as it is green on a head with current main.
- Before each merge: merge current main in, re-run `scripts/extract.sh`, get CI green on that head, read notifications, then merge. Check main's CI afterwards; if main goes red, HOLD and tell the parent.
- Resolve `Cargo.toml` as a sorted union.
- Lesson: a PR that edits a crate's `.rs` must regenerate `lean/Generated` against current main just before merging. The source-line comments are absolute line numbers.
- GitHub access is `gh api` REST only. Merge with `gh api -X PUT repos/ascrivener/jam-rs-verified/pulls/N/merge -f merge_method=squash -f sha=<head>`.

## My open PRs (heads as of this note)
| PR | Branch | Head | State |
|---|---|---|---|
| #123 preimages | claude/stf-preimages-acc | ce72ae4 | main 740d351 merged in and re-extracted; merge when CI green (main has since moved only by Lean-only #171, merges cleanly). Later: Blake2b sweep change (bound → jam_hash::Blake2b256, add preimages_blake2b) after #138 |
| #176 state root | claude/state-root | 48b6deb | base claude/block-import-state (CI won't run until base is main). Retarget to main once block-import-state lands. Follow-up after #138: drop the jam_shuffle bound (single Blake2b256) |
Merged today: #129 (safrole, 740d351), #132 (history, 3f03f5e), #117 (disputes, 7ec9f50), #146 (recompiler audit fixes, cb2373e) and #121 (service stats, caaaaf6). #166 was closed as a duplicate of #165; main was fixed by #167 instead.

**To refresh a branch:** `scratchpad/refresh.sh <branch…>` (scratchpad = /tmp/claude-0/-home-user-jam-rs-verified/648521e0-f867-5ca0-b0c0-c4509ac8b128/scratchpad). It merges origin/main and auto-resolves `Cargo.toml` (sorted union), `jam-difftest/src/main.rs`, `lean/DiffTest.lean`, top-level `lean/*.lean` import lists and README rows (`resolve.py`). It then re-extracts, builds, runs AxiomCheck, commits and pushes. A scratchpad can be lost; the logic is simple to rewrite.

## Follow-up PRs to open after their bases merge
- Disputes vectors: claude/stf-disputes-vectors (86155fd), after #117. Merge main first.
- Safrole vectors: claude/stf-safrole-vectors (e9d0063), after #129. Merge main first. The PR body must:
  - list the `nullTo081` expected-output edit with jam-lean's justification (GP v0.8.1 #543, eq. `nullvalkey`);
  - state that the ring VRF is an oracle, not real crypto.

## STF audit follow-up (branch claude/stf-audit-fixes, 24f40d9, no PR yet)
Audit: `docs/audits/stf-2026-11-30.md` (#163). Done on the branch:
- **M1, assurances half:** `Refines.JamAssurances.assurances_rhoInv` (new file `Refines/JamAssurances/Inv.lean`, approved edit to #111's area). On success: RhoInv ρ‡ and ReportSorted of every report in R.
- **M2, π′_C:**
  - `Spec.Reports.LoadOK`, `checkReportLoad_ok`, `guarantees_ok_load` (core-ascending plus LoadOK per report);
  - `Refines.JamStatistics.coreStats_fits` and `coreStats_fits_bridged` (Refines/JamStatisticsFits.lean), the latter discharging the R field widths from the Rust u32/u16;
  - `Spec.Assurances.assurances_ok_length` (|R| ≤ |ρ|). |ρ| = C is the chain-invariant child's `Spec.StateInv.RhoBound` (#164).
- **m1:** four isolated RefineLoadTooHigh tests (imports, exports, xt count, input size).
- **m2:** a comment in `jam-statistics/src/tests.rs`: bundle_len, da_load and popularity overflow cannot be reached by a test (> 2^31 reports or 2^64 bitfields).
- **m4, reports half:** `Spec.Reports.resultSize_ok/_err`, used in Refines/JamReports.
- **README:** the jam-statistics row cites `coreStats_fits_bridged` for the π′_C 2^64 bound, lists its hypotheses, and says block-level composition is not proved (24f40d9).

Still to do:
- **M1, disputes half (after #117):**
  - add `RhoInv res.val` to `clear_non_positive_loop_spec` / `clear_non_positive_spec`, invariant: every out entry is none or the rho0 entry;
  - thread it into `disputes_transition_spec`'s postcondition as `∀ o, r = .Ok o → RhoInv o.assignments.val`;
  - add the standalone `disputes_rhoInv`;
  - rewrite the README rows (assurances, disputes) as the chain σ.avail → ρ† → ρ‡ → ρ′.
  - The chain-invariant child (`session_01FAPLsbvYSkCQEAkDxa8Kzj`) consumes it and will not write it. Keep `Spec.Disputes.disputesTransition_eq` stable: they build a corollary on it.
- **m4, history half (after #132):** `Spec.History.zeroHash_eq`, replacing `simp [JAM.zeroHash]` in Refines/JamHistory.lean (~line 195).
- **n3 (after #117):** a comment at crates/jam-disputes/src/lib.rs:550, saying BadVoteSplit is unreachable there. This is a Rust change, so re-extract.
- **README:** reword README:147's π′_C part only (π′_S is the block-import child's).
- **PR body Claims:** list assurances_rhoInv, guarantees_ok_load, coreStats_fits(_bridged), assurances_ok_length and disputes_rhoInv; note that the field widths are discharged at the use site.
- Dropped: n1 (ψ growth), which belongs to the chain-invariant child.

## State root (PR #176, branch claude/state-root, worktree /home/user/wt-state)
Done and pushed: `lean/Refines/JamBlock/StateRoot.lean` proves `serialize_state_spec` (sortedMap = (stateOf s).serialize) and `state_root_spec` (octets = (stateOf s).root) under HashRefines (both instances), StateInvR and `SerialFits` (named fields c1..c16 + dict, concrete ≤ Usize.max inequalities). Witnesses: `state_root_blake2b`, `state_root_model`, `serialFits_of_lt` (< 2^32 sufficiency), `state_root_empty` (hypothesis-free). Spec helpers in `Spec/StateSerialize.lean`. README rows: SerialFits "physical capacity, undischarged; pending Adam's confirmation for the final theorem"; the < 2^32 row notes 64-bit targets are unproved (Aeneas keeps usize abstract). Approved by parent: signatures, SerialFits wording, encode_mmr_fit_spec. Local: lake build clean, AxiomCheck 7535, cargo test jam-block 15/15.

## Other decisions on record
- The recompiler audit report is `docs/audits/recompiler-2026-11-30.md` (in #146).
- The crypto child's `safrole_real` / `seal_valid_real` names are confirmed; #129's shapeWitness docstring says "(to come)".
