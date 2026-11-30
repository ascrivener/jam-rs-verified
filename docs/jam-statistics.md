# jam-statistics: activity statistics (GP v0.8.1 §13)

| Rust (`crates/jam-statistics`) | jam-lean (`JAM/Statistics.lean`) | Theorem (`lean/Refines/JamStatistics.lean`) |
|---|---|---|
| `validator_stats` | `JAM.validatorStats` ($(\pi_V, \pi_L) \mapsto (\pi'_V, \pi'_L)$, §13.1) | `Refines.JamStatistics.validator_stats_spec` (witness `validator_stats_tiny`) |
| `core_stats` | `JAM.coreStats` ($\pi'_C$, §13.2) | `Refines.JamStatistics.core_stats_spec` (witness `core_stats_tiny`) |
| `service_stats` | `JAM.serviceStats` ($\pi'_S$, §13.2) | `Refines.JamStatistics.service_stats_spec` (`lean/Refines/JamStatisticsService.lean`; hypothesis `h64`) |
| `active_services`, `service_record`, `service_digests`, `provision`, `acc_of` | $\mathbf{s}$, one record, $R(s)$, the provision, $\mathbf{S}[s]$ | `active_services_spec`, `service_record_spec`, `service_digests_spec`, `provision_spec`, `acc_of_loop_spec` |
| `dagger_one`, `dagger_all`, `ddagger`, `credit`, `same_epoch` | the parts of `validatorStats` | `dagger_one_spec`, `dagger_all_spec`, `ddagger_spec`, `credit_spec`, `same_epoch_spec` |
| `add_digest(s)`, `incoming_totals`, `da_load`, `popularity` | $R(c)$, $L(c)$, $D(c)$ and the popularity sum | `add_digest_spec`, `add_digests_spec`, `incoming_totals_spec`, `da_load_spec`, `popularity_spec` |
| `add`, `hash_eq`, `contains_hash`, `assured_by`, `preimages_size` | checked $+$, octet equality, membership, $\sum \lvert\mathbf{p}_d\rvert$ | `add_spec`, `hash_eq_spec`, `contains_hash_spec`, `assured_by_spec`, `preimages_size_spec` |

**π′_S.** `service_stats` collects the active services $\mathbf{s}^R \cup \mathbf{s}^P \cup
\mathcal{K}(\mathbf{S})$ into a jam-collections `SortedSet<u32>`, then, in ascending order, computes each
service's record and inserts it into a `SortedMap<u32, ServiceRecord>`. Accumulation's statistics
$\mathbf{S}$ come as jam-work's `AccStat`s; like jam-lean's `List.lookup`, the first entry for a
service is used (uniqueness of $\mathbf{S}$'s services is not assumed or proved here). The output map
bridges through `sortedMap u32Nat srec` (the ofList-under-invariant exception; `MapInv` of the result
is proved). The only hypothesis is the project's `h64 : 2^32 < Usize.max`: the services are distinct
`u32`s, so at most $2^{32}$ of them, which bounds every set and map below `usize::MAX`. jam-lean is
used through `Spec.Statistics.serviceStats_getElem?` (a service has a record exactly when it is
active, and the record is `servRec`).

**Counters.** jam-lean's counters are natural numbers. The Rust keeps them as `u64` and adds with
`checked_add`. Each theorem is stated without hypotheses about the counters:
- the Rust returns `Some` exactly when every field of every record of jam-lean's result is below
  $2^{64}$, and then it returns that result through the bridges;
- otherwise it returns `None`.

Formally, `VResP`, `CResL` and `SResM` say: `some` bridges to jam-lean's value, and `none` implies `¬ ∀ r, VFits r`
(respectively `CFits`, `SFits`). Since every bridged record fits (`Bridge.vFits_vrec`, `cFits_crec`), `some`
happens exactly when jam-lean's records fit. To keep this an exact characterisation, the Rust forms
only sums that jam-lean's result holds:
- the author's preimage octets are summed only when the author indexes $\kappa'$;
- within an epoch, a $\pi_V^\dagger$ entry past $|\kappa'|$ is never formed;
- the digest count of $R(c)$, which $\pi'_C$ does not hold, is not kept.

**Open item: block import needs the counters to fit.** A block-import theorem will need `Some`. That
requires a bound on the prior state, e.g. "validator counters reset each epoch and grow by at most a
per-block amount, so they stay far below $2^{64}$". This bound is not proved here. It is a
precondition to discharge when block import is assembled (README preconditions table).

**Hypotheses.**
- `validator_stats_spec`: `params.epochLen = epoch_len`.
- `core_stats_spec`: `params.coreCount = core_count`.
- `service_stats_spec`: `h64` (the 64-bit target, as for jam-pvm).
- Both are satisfiable: `validator_stats_tiny` and `core_stats_tiny` apply the theorems at
  `JAM.Params.tiny`.

**Bridges** (`lean/Bridge/JamStatistics.lean`). Each is field by field and computes nothing:
- `Bridge.vrec` and `Bridge.crec`: records, each `u64` read as its value (`vrec_injective`,
  `crec_injective`);
- `Bridge.preimage` (in `Bridge/JamCodec.lean`, on jam-codec's shared `Preimage`, which jam-statistics re-exports): an $\mathbf{E}_P$ pair (`preimage_injective`);
- `Bridge.srec`: a service record, its pairs and triple built from the fields (`srec_injective`);
  `Bridge.Work.accStatOf` (jam-work) for $\mathbf{S}$'s entries;
- reused from the codec: `Bridge.workReport`, `Bridge.hashList`, and `Bridge.hashSet` for the reporters
  $\mathbf{G}$, which is read only through membership, so its order does not matter.

The validator input is `Refines.JamStatistics.vInput`, the Rust arguments read field by field.

**Behaviour kept from jam-lean.**
- `epoch_len = 0` reads as one epoch, as natural-number division by 0 gives 0.
- An absent $\pi_V^\dagger$ entry reads as zero.
- A missing bitfield bit reads as unset.
- $|\pi'_V| = |\kappa'|$ (the length of `active_ed`).

**Not proved.** The GP's $\mathbb{N}_{2^{32}}$ bound on validator records in the state encoding (a
codec concern). The bound on the prior state discussed above. That $\mathbf{S}$ has unique services.

**Tests.**
- The unit tests compare both functions against a transcription of jam-lean over `u128` on random
  inputs.
- Each overflow is exercised alone (`validator_overflow_paths`, `core_overflow_paths`,
  `service_overflow_paths`), together with the counterparts that must not fail.
- `service_matches_reference` also checks the key order and that the first accumulation entry wins.
- The differential test (`stat_val`, `stat_core`, `stat_svc`) covers counters near `u64::MAX` and
  services near `u32::MAX`.
- The provision size and the refinement and provision counts would need more than $2^{64}$ octets or
  digests to overflow; no test reaches that; the theorem covers it.
- The bundle-length sums $L(c)$ and $D(c)$ add `u32` values, so overflowing them needs over $2^{32}$
  reports. No unit test reaches that; the theorems cover it.
