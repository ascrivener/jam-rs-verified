# jam-disputes: the disputes transition (GP v0.8.1 §10)

`crates/jam-disputes` implements jam-lean's `JAM.disputesTransition` (`JAM/Disputes.lean`). It checks
the disputes extrinsic $\mathbf{E}_D = (\mathbf{E}_V, \mathbf{E}_C, \mathbf{E}_F)$ against $\tau$,
$\kappa$, $\lambda$ and $\psi$. It gives $\psi'$, the cleared assignments $\rho^\ddagger$ and the
offenders marker $\mathbf{H}_O$.

## Shape

- **Types.**
  - The extrinsic types `Judgment`, `Verdict`, `Culprit`, `Fault` and `Disputes` live in jam-codec,
    next to `Guarantee` and `Assurance`. Their encoders are not proved yet; block decoding will
    add them.
  - `DisputesState` lives here. It holds four jam-collections `SortedSet<Hash>`s.
  - So do `DisputesError`, with jam-lean's errors (the vectors' names) in jam-lean's order,
    `Outcome` and `DisputesOutput`.
- **Crypto is a parameter.**
  - Ed25519 comes through `jam_ed25519::EdVerify`; the `Zip215<H: Sha512>` instance is the proved
    one.
  - Blake2b, for $\mathcal{H}(\mathcal{E}(r))$ of each report in ρ, comes through jam-hash's
    `Blake2b256`; the proved `jam_hash::Blake2b` discharges its hypothesis.
- **Order of checks.** Exactly jam-lean's:
  1. the three length bounds ($\le 16$ verdicts, culprits and faults);
  2. the verdicts' order by report hash;
  3. each verdict in turn: its age, its judgments' order, the vote count
     $\lfloor 2|\mathbf{k}|/3 \rfloor + 1$, each judgment's index and signature, that the report
     is not already judged, and the vote split;
  4. the culprits' order, then each culprit: its verdict is bad, its key is in $\mathbf{k}$, its
     signature;
  5. the faults' order, then each fault: $r \in \psi'_B \Leftrightarrow r \notin \psi'_G
     \Leftrightarrow v$, its key, its signature;
  6. last, every good verdict has a fault.
  - A key outside $\mathbf{k}$ is reported as `OffenderAlreadyReported` when it is in $\psi_O$.
    Otherwise it is `BadGuarantorKey` or `BadAuditorKey`.
- **Arithmetic.** $\lfloor 2k/3 \rfloor$ is computed as
  $2\lfloor k/3 \rfloor + \lfloor 2(k \bmod 3)/3 \rfloor$, so it cannot overflow. The age test
  runs on `u64`.
- **ψ′.** Each set is rebuilt by `SortedSet::insert`: the old members first, then the new ones.
- **ρ‡.** Each core is moved out of ρ in turn (`mem::replace`). The report is encoded with
  jam-codec's proved encoder and hashed. The core is cleared when some verdict on that hash is bad
  or wonky.

## Theorems (`lean/Refines/JamDisputes/`)

**`disputes_transition_spec`** is the main theorem.
- **What it proves:**
  - The Rust returns, without panicking, `JAM.disputesTransition params c` of the bridged inputs:
    the same error, or the same ψ′, ρ‡ and $\mathbf{H}_O$.
  - On success, ψ′ satisfies `StateInv`.
- **Hypotheses:**
  - `hepoch : params.epochLen = epoch_len.val`;
  - `EdVerifyRefines … c` (Ed25519); its message-length guard is discharged inside the proofs,
    since every signed message is at most 45 octets;
  - `HashRefines` (Blake2b);
  - `StateInv ψ`: the four sets are strictly ascending, a type invariant every `SortedSet`
    operation keeps;
  - `StateCap ψ`: room for the transition's insertions (at most +16 in ψ_G, ψ_B and ψ_W, and +32
    in ψ_O). It is a physical capacity bound: the sets grow by at most 16 or 32 per block, so it
    holds for any chain shorter than about $2^{59}$ blocks;
  - `RhoInv ρ`, as for assurances. Its `hfit` part is discharged by the reports transition's
    `guarantees_rhoInv`.
- **Bridges:**
  - `disputesInput`, `disputesState` (`sortedSet octets32`, injective under `StateInv`),
    `disputesError`, `outcome`, `verdictEntry`, `disputesOutput` and `disputesResult`;
  - jam-codec's `judgment`, `verdict`, `culprit`, `fault` and `disputes`, each proved injective;
  - `availAssignments` from assurances.
- **Does not prove:**
  - Blake2b, which is a hypothesis here, discharged in `disputes_transition_model` by jam-hash's proved `Blake2b`;
  - Ed25519 is proved, but SHA-512 is a hypothesis inside it;
  - encoders for the dispute types;
  - that ψ′ satisfies `StateCap` (the next block's ψ needs it again; see the capacity bound above);
  - GP bounds beyond those jam-lean checks.

**`disputes_transition_model`** applies `disputes_transition_spec` at jam-hash's proved `Blake2b` and the
proved `Zip215` Ed25519 over jam-lean's SHA-512, for `JAM.crypto srs`. `emptyState_inv` shows that
the empty ψ satisfies `StateInv` and `StateCap`. `rhoInv_empty` shows that an all-empty ρ satisfies
`RhoInv`.

**Building blocks:**
- `vote_message_spec`, `guarantee_message_spec`;
- `verdict_outcome_spec` ($V(a, \mathbf{j})$);
- `votes_ordered_spec`, `verdicts_ordered_spec`, `culprits_ordered_spec`, `faults_ordered_spec`;
- `check_votes_loop_spec`, `check_verdict_spec` (jam-lean's `checkVerdict`),
  `check_verdicts_loop_spec`;
- `verdicts_spec` ($\mathbf{v}$);
- `add_judged_spec`, `add_offenders_spec`, `posterior_spec` (ψ′, by membership);
- `is_offence_key_spec` ($\mathbf{k}$), `offence_key_error_spec`;
- `check_culprits_loop_spec`, `check_faults_loop_spec`;
- `enough_faults_loop_spec`, `negative_loop_spec`;
- `clear_non_positive_spec` (ρ‡), `offenders_mark_spec` ($\mathbf{H}_O$).

**Spec layer.** `lean/Spec/Disputes.lean` restates jam-lean:
- `checkVerdict_eq` and `disputesTransition_eq`: chains of conditions, with the loops as `forM`;
- `mem_posterior_good`/`bad`/`wonky`/`offenders`;
- `offenceKeys_contains`, `clearNonPositive_eq`, `offendersMark_eq`, `verdicts_eq`;
- the context strings `Xvalid_eq`, `Xinvalid_eq`, `Xguarantee_eq`.

## Tests

- `src/tests.rs` uses a toy hash and a toy signature, so it covers the logic only:
  - `each_error_alone`: one case per error that only that check catches;
  - `valid_cases`: good, bad and wonky verdicts with their culprits and faults;
  - `clears_bad_and_wonky_reports`: ρ‡.
- The difftest (`crates/jam-difftest/src/disputes.rs`, `lean/DiffTest/JamDisputes.lean`) builds
  valid extrinsics, mostly with one random mutation each, and runs the full transition on both
  sides with the same toy signature. ρ is all-empty there, so the Blake2b parameter is not called.
- The davxy `stf/disputes` vectors (tag v0.8.0, pinned as in jam-lean;
  `crates/jam-vectors/tests/disputes.rs`) run `disputes_transition` with the real primitives on
  every tiny and full case. The signatures are checked by the proved `jam_ed25519::Zip215` instance,
  and 𝓗(ℰ(r)) of each report in ρ uses jam-hash's proved `Blake2b`. The output (𝐇_O, or the error
  by the vectors' name) and the post-state's ψ and ρ must match. jam-lean records no v0.8.1 change
  to §10 that alters these expected outputs, so they apply unedited.
