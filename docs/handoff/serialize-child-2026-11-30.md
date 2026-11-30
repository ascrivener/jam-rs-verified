# Handoff: the safrole / disputes / history / serialize child (2026-11-30, updated 17:50 UTC)

Session `session_01FAPLsdpHi9zLB6aFuJQTt2`, a child of the parent session `session_01FAPLsdKXq86WuSpB5fCYVg`.

## Merge rules (the parent, Adam; as of 16:21 UTC)
- **HOLD #129 until #159 (block-import) merges** (parent, 17:31): #159 depends on jam-codec. Keep #129 green; merge it right after #159, re-merging main first.
- **Lanes.** The codec lane is serial: #117 (merged 7ec9f50) → #129 → #123 (#123 also after #159, which touches jam-accumulate) → then crypto's #145. #132 (history) is in the parallel lane and merges as soon as it is green on a head with current main.
- Before each merge: merge current main in, re-run `scripts/extract.sh`, get CI green on that head, read notifications, then merge. Check main's CI afterwards; if main goes red, HOLD and tell the parent.
- Resolve `Cargo.toml` as a sorted union.
- Lesson: a PR that edits a crate's `.rs` must regenerate `lean/Generated` against current main just before merging. The source-line comments are absolute line numbers.
- GitHub access is `gh api` REST only. Merge with `gh api -X PUT repos/ascrivener/jam-rs-verified/pulls/N/merge -f merge_method=squash -f sha=<head>`.

## My open PRs (heads as of this note)
| PR | Branch | Head | State |
|---|---|---|---|
| #132 history (+E_M, Keccak corollary) | claude/stf-history | b39d773 | main 7ec9f50 merged in; CI running; merge when green (parallel lane) |
| #129 safrole (+BsVrf/BsRing +300 guard, hlen, #136 types reconciled) | claude/stf-safrole | 0e377a4 | main 7ec9f50 merged in (codec conflicts with #117 resolved by keeping both sides); CI running; HOLD until #159 |
| #123 preimages | claude/stf-preimages-acc | 5b4a4c7 | after the Blake2b sweep switches jam-account: change the bound to `jam_hash::Blake2b256` and add `preimages_blake2b`. jam_codec::Preimage and Bridge.preimage are now on main (from #121), so drop #123's copies |
Merged today: #117 (disputes, 7ec9f50), #146 (recompiler audit fixes, cb2373e) and #121 (service stats, caaaaf6). #166 was closed as a duplicate of #165; main was fixed by #167 instead.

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

## State.serialize (branch claude/state-serialize, f7fa20f; based on block-import, main merged in)
Proved in `lean/Refines/JamBlock/Serialize.lean`:
- **Keys:** key_of_index, key_of_service, key_of_service_hash, key_of_preimage.
- **The Component trait:** put_seq / put_var_seq.
- **Encoders:**
  - C(1), C(2), keys, C(3) part 1 (encode_recent_history), C(5) (encode_disputes over SortedSet);
  - C(10), C(12), C(13) validator and core records, C(14) ready (with jam-accumulate's ReadyEntry/ReadyInv), C(15), C(16), C(255).
- **Dictionary:** key31_keyRefines, dict_insert_spec, put_account_spec, put_accounts_spec, dict_entries_spec, dict_root_spec (Trie.root via jam-trie). The assembly will use `Std.ExtTreeMap.ofList_eq_foldl`.

Blocked on:
- #135's `State` type (the skeleton has landed; State is not yet on main);
- C(4) γ (#129 for SealKeys; Ticket.encode is on main since #136);
- C(13) service part (#121 has now merged, so this is unblocked: ServiceRecord is on main).

Approved conditions from the parent: StateInv = StateOrderInv ∧ BalanceBound; SerialFits is a physical bound in the README table; Key31 is a newtype over jam_trie::Key; the ReadyEntry encoder lives in serialize.rs.

The Refines/JamBlock.lean import line was agreed with the block-import child. The strip-dep-types limitation (no local-trait impl on a dependency type) is noted in serialize.rs and the extract.sh header.

## Other decisions on record
- The recompiler audit report is `docs/audits/recompiler-2026-11-30.md` (in #146).
- The crypto child's `safrole_real` / `seal_valid_real` names are confirmed; #129's shapeWitness docstring says "(to come)".
