# jam-reports: the guarantees transition (GP v0.8.1 §11.3–11.5)

`crates/jam-reports` implements jam-lean's `JAM.guarantees` (`JAM/Reports.lean`): the guarantees
extrinsic $\mathbf{E}_G$ is checked, then $\rho'$, the reporters $\mathbf{G}$ and the reported
packages are computed.

## Shape

- **Types.**
  - `WorkReport`, `Guarantee` and `AvailAssignment` live in jam-codec, with proved encoders.
  - `RecentBlock` is jam-codec's (shared with history), bridged by `Bridge.recentBlock`.
  - `ReportsInput`, `ReportsError` (jam-lean's 32 errors) and `ReportsOutput` live here.
- **Parameters.**
  - Ed25519 comes through `jam_ed25519::EdVerify`. The `Zip215` instance is the proved one.
  - Blake2b comes through `jam_hash::Blake2b256`.
  - The lookup-anchor ancestry condition comes through the `LookupAnchor` trait, as jam-lean takes it as a function. The trait is an instance trait (`fn known(&self, x)`), and `guarantees` takes `anchor: &A`, so block import can pass an anchor set built from the ancestor headers.
- **Order of checks.** jam-lean's order, documented at `JAM.guarantees`:
  1. cores ordered;
  2. for each guarantee: `checkGuarantee` (core index, credential count and order, slot window,
     then each signer under $\mathbf{M}$ or $\mathbf{M}^\ast$), the report's shape, the erasure-shard
     count, the core free, the authorizer, each digest's service, the gas sum, then the work-package
     limits;
  3. the duplicate-package check on $p$;
  4. for each report: the anchor, the lookup anchor's age and ancestry, the package not already known,
     the segment-root lookup, the prerequisites, and the code hashes.
- **Arithmetic.**
  - It follows jam-lean's natural numbers: truncated subtraction, and division and remainder by 0 as in `Nat`.
  - `u128` is used only for sums that can exceed $2^{64}$, with a comment at each site.
  - The six digest sums stay below $2^{109}$, because every caller runs after `check_report_shape`
    has bounded the digest count by $\mathsf{I}$ (a `u32`).
- **Capacity.** The reporters set holds at most $3 \cdot 2^{16}$ keys: cores strictly increase and
  are `u16`, so there are at most $2^{16}$ guarantees. No capacity hypothesis is needed.
- **ρ′.** Each guarantee is moved into its core with `mem::replace`. jam-lean's `find?` agrees
  because the cores are distinct, which the first check establishes.

## Theorems (`lean/Refines/JamReports/`)

**`guarantees_spec`** is the main theorem.
- **What it proves:** the Rust returns, without panicking, `JAM.guarantees params c` of the bridged
  inputs.
- **Hypotheses:**
  - `HashRefines` (Blake2b);
  - `EdVerifyRefines … c` (Ed25519);
  - `AnchorRefines` (lookup-anchor ancestry);
  - `InputInv i` (the input collections' order invariants);
  - `AccountsInv δ`;
  - `GuaranteeOk x` for each guarantee: `ReportSorted` and `hfitX`, the report's encoding fitting
    in a `usize`. `hfitX` is to be discharged by block decoding at assembly.
- **Bridges:**
  - `reportsInput`, `reportsError` and `reportsOutput`/`reportsResult`, each proved injective
    (`Bridge.*_injective…`);
  - jam-codec's `recentBlock` (`recentBlock_injective_of_inv`);
  - jam-codec's `guarantee`, `workReport` and `availAssignments`;
  - jam-account's `accountsOf`;
  - jam-work's `paramsOf`.
- **Does not prove:**
  - Blake2b, which is a hypothesis;
  - SHA-512 inside the proved Ed25519, which is a hypothesis;
  - `lookupAnchorKnown` over headers, which is left to assembly;
  - `knownPackages`, which is an input here;
  - `hfitX`.

**`guarantees_model`** applies `guarantees_spec` at jam-lean's Blake2b, the proved `Zip215`
Ed25519 over jam-lean's SHA-512 (`JAM.crypto srs`), and a constant anchor instance
(`anchorConst_refines`). **`guarantees_blake2b`** is the same with the proved `jam_hash::Blake2b`
in place of jam-lean's Blake2b, so no hash hypothesis is left.

**`encode_length_of_shape`** and **`guarantees_rhoInv`** concern ρ′ for the next block.
- `encode_length_of_shape`: a report that passes `checkReportShape` encodes to at most
  `reportBound params` $= 438 + 64\mathsf{J} + \mathsf{W}_R + 139\mathsf{I}$ octets.
- `guarantees_rhoInv`: if ρ satisfies `RhoInv` and `reportBound params ≤ usize::MAX`, then the ρ′ of a
  successful transition satisfies `RhoInv`. This is the hypothesis of the assurances theorem, so its
  `hfit` is discharged for every ρ′ the transition produces.
- `reportBound_full` and `reportBound_tiny` show the bound fits for both chain parameter sets.

**Building blocks:**
- `check_report_shape_spec`, `check_report_load_spec` (given the digest-count bound), `check_anchor_spec`;
- `rotate_spec`, `permute_spec`, `blacklist_spec`, `assignments_spec`, `prior_assignments_spec`;
- `guarantee_message_spec`, `credential_ordered_spec`, `cores_ordered_spec`, `check_credentials_loop_spec`
  (against `mapM credCheck`), `check_guarantee_spec`;
- `check_services_spec`, `authorized_spec`, `core_free_spec`, `first_pass_loop_spec`;
- the second-pass helpers, `second_pass_loop_spec`, `reported_packages_spec`, `post_rho_loop_spec`.

**Spec layer.** `lean/Spec/Reports.lean` restates jam-lean:
- `guarantees_eq` (first pass, duplicate check, second pass, ρ′);
- `checkGuarantee_eq`, `guaranteeStep_eq`, `reportStep_eq`;
- `checkReportShape_eq`, `checkReportLoad_eq`, `checkAnchor_eq`;
- `assignments_eq`, `priorAssignments_eq`, `permute_eq`, `rotate_eq`, `blacklist_eq`;
- `orderedUniqByNat_iff`/`_pairwise`;
- `guarantees_ok_shape`.

## Tests

`crates/jam-reports/tests/reports.rs` uses stub crypto. It has one test per error, each caught only
by that check, covering all 32 errors and both paths of `BadCoreIndex`, `LookupAnchorNotRecent` and
`DuplicatePackage`.
