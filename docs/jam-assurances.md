# jam-assurances: the assurances transition (GP v0.8.1 §11.2)

`crates/jam-assurances` implements jam-lean's `JAM.assurances` (`JAM/Assurances.lean`): the
assurances extrinsic $\mathbf{E}_A$ is checked, then the newly available reports $\mathbf{R}$ and
$\rho$ after assurances are computed.

## Shape

- **Types.** `Assurance`, `AvailAssignment` and `Guarantee` live in jam-codec (with proved encoders).
  `AssurancesInput` and `AssurancesError` live here; the errors are jam-lean's (the vectors' names).
- **Crypto is a parameter.**
  - Ed25519 comes through `jam_ed25519::EdVerify`. The `Zip215<H: Sha512>` instance is the proved one.
  - Blake2b comes through `jam_hash::Blake2b256`; `assurances_blake2b` applies the theorem to the
    proved `jam_hash::Blake2b`, with no hash hypothesis.
- **Order of checks.** jam-lean's order: each assurance in turn, then within it the assurer index's
  range, the strict order of assurers, the signature over
  $\mathsf{X}_A \frown \mathcal{H}(\mathcal{E}(\mathbf{H}_P, f))$, and finally the bits.
  - The signed message reuses jam-codec's proved `encode_hash` and `encode_bits`.
- **Availability.** It is computed without overflow: $3n > 2v$ is checked as
  $n > v - \lfloor v/3 \rfloor - [v \bmod 3 \ne 0]$ $(= \lfloor 2v/3 \rfloor)$.
- **ρ′.**
  - The encodings of $\mathbf{R}$ are computed first.
  - Then each core is moved out of ρ in turn (`mem::replace`): an available core's report goes to
    $\mathbf{R}$, and its core is cleared.
  - Any other core is cleared when its report's encoding is in $\mathbf{R}$, when it timed out
    ($\mathbf{H}_T \ge t + \mathsf{U}$), or when $|\kappa| \ne |\kappa'|$, as in jam-lean.

## Theorems (`lean/Refines/JamAssurances/`)

**`assurances_spec`** is the main theorem.
- **What it proves:** the Rust returns, without panicking, `JAM.assurances params c` of the bridged
  inputs.
- **Hypotheses:**
  - `HashRefines` (Blake2b);
  - `EdVerifyRefines … c` (Ed25519);
  - `htimeout`;
  - `RhoInv ρ`: every report carries `ReportSorted`, and its encoding fits in a `usize`.
- **Bridges:** `assurancesInput`, `assurancesError`, `availAssignments` and `assurancesResult`, plus
  jam-codec's `assurance` and `workReport`.
- **Does not prove:**
  - Blake2b, which is a hypothesis;
  - Ed25519 is proved, but SHA-512 is a hypothesis inside it;
  - anything about ρ before disputes;
  - `hfit`, which the reports transition will discharge.

**`assurances_model`** applies `assurances_spec` at jam-lean's Blake2b and the proved `Zip215`
Ed25519 over jam-lean's SHA-512, for `JAM.crypto srs`. Only `RhoInv` remains as a hypothesis.

**Building blocks:**
- `assurance_message_spec` (the signed message, 45 octets);
- `check_assurance_spec` (one assurance's checks, which is jam-lean's `checkAssurance`);
- `check_all_loop_spec`;
- `count_loop_spec`, `two_thirds_spec` and `available_spec`;
- `available_encodings_loop_spec`;
- `contains_bytes_loop_spec`;
- `assurances_loop_spec`.

**Spec layer.** `lean/Spec/Assurances.lean` restates jam-lean: `checkAssurance_eq`,
`assurances_eq` (the checks, then `availableReports` and `postRho`), `assuranceMessage_eq` and
`Xavailable_eq`.

## Tests

`tests/assurances.rs` uses stub crypto, so these tests cover the logic only. They include:
- one test per error that only that check catches;
- the check order within an assurance;
- the two-thirds threshold (5 of 6 versus 4 of 6);
- timeout boundaries;
- the validator-set change;
- clearing a core whose report has the same encoding as an available core's.
