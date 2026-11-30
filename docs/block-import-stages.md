# Block import by stage: the interface between the stage proofs and the spine

`crates/jam-block/src/import.rs` runs block import as one Rust function per jam-lean stage
(`lean/Spec/BlockImport.lean`). `import_block_with` only chains them. Each stage has one theorem, in
its own file, of the shape

```lean
rust_stage … ⦃ r => Bridge.Block.Lifts bridge r (Spec.BlockImport.<stage> params c σ B …) ⦄
```

- σ is `Bridge.Block.stateOf s` for the Rust pre-state `s`.
- B is `Bridge.Block.blockOf b` for the Rust block `b`.
- `params` is `Bridge.Work.paramsOf rp`.
- `Lifts` (`lean/Bridge/JamBlockError.lean`): success maps through `bridge`; failure maps through
  `blockErrorOf`. It never holds of `Err Internal`, so each stage theorem also proves `Internal`
  unreachable in that stage.

A stage's Rust arguments are pieces of `s` and `b`. Its hypotheses say which pieces they are, as
Rust equalities (`psi = s.disputes`) or, for derived pieces, as the helper spec the spine already has
(`eds_spec`: `active_ed.val.map alist = (s.active.val.map alist).map JAM.ValidatorKey.ed`). Each
stage also takes the hypotheses of the component theorem it calls, unchanged. Any new hypothesis is
flagged to the parent before use.

| Rust stage | jam-lean | file | component theorems | owner |
|---|---|---|---|---|
| `collect_inputs` | the `X.guarantees.map …` / `X.assurances.map …` reads in `afterGuarantees` | `Refines/JamBlock/Inputs.lean` | none | spine |
| `header_stage` | `headerStage` | `Refines/JamBlock/StageHeader.lean` | `header_hash`; state_root (#176), extrinsic_hash (hash child) as hypotheses `root`/`xh` | spine |
| `disputes_stage` | `disputesStage` | `Refines/JamBlock/StagesPre.lean` | `disputes_transition_spec`, `hashes_eq_spec` | piece A |
| `safrole_stage` | `safroleStage` | `StagesPre.lean` | `safrole_spec`, `epoch_mark_eq_spec`, `tickets_mark_eq_spec`, `copy_hashes_spec` | piece A |
| `seal_stage` | `sealStage` | `StagesPre.lean` | `seal_valid` spec (JamSafrole), `encode_unsigned` (`Refines/JamBlock/Encode.lean`) | piece A |
| `assurances_stage` | `assurancesStage` | `StagesPre.lean` | `assurances_spec` | piece A |
| `guarantees_stage` | `guaranteesStage` | `Refines/JamBlock/StageGuarantees.lean` | `guarantees_spec`, `ancestry_known`, `known_packages_known`, `eds_spec`, `clone_recents_spec` | spine |
| `after_guarantees` | `afterGuarantees` | `Refines/JamBlock/StagesPost.lean` (or `PostAcc.lean` + `PostStats.lean`) | accumulate (StfCap/StfModel), `acc_out_root`, `recent_history_of`, preimages (#123), `authorizations`, validator/core/service stats | piece B |
| `import_block_with` | `importBlockWith` via `importBlockWith_eq`, `throughGuarantees_stages` | `Refines/JamBlock/Import.lean` | the stage theorems | spine |

## Success bridges

| stage | `bridge` |
|---|---|
| `header_stage`, `seal_stage` | `fun () => ()` |
| `disputes_stage` | `Bridge.disputesOutput` |
| `safrole_stage` | `Bridge.JamSafrole.state` |
| `assurances_stage` | `fun (a, ρ) => (a.val.map workReport, availAssignments ρ.val)` |
| `guarantees_stage` | `Bridge.reportsOutput` |
| `after_guarantees` | `fun (s', t) => (stateOf s', importTrace t)` (on the result's first component; the second is the `Invoke` state) |

## `after_guarantees`'s jam-lean `Pre`

`after_guarantees` takes the Rust `Pre {recent_dagger, psi, saf, avail, g_out}`. Its theorem holds for
every jam-lean `p : Spec.BlockImport.Pre` that satisfies all of these:
- `p.recentDagger = pre.recent_dagger.val.map recentBlock`;
- `p.dOut.state = disputesState pre.psi`;
- `p.saf' = Bridge.JamSafrole.state pre.saf`;
- `p.avail = pre.avail.val.map workReport`;
- `p.gOut = reportsOutput pre.g_out`.

It also requires `Kept`'s fields to be `s`'s (Rust equalities) and `inp` to satisfy
`collect_inputs_spec`'s postcondition (each list as the bridged `B.extrinsic` projection that
`afterGuarantees` reads).
