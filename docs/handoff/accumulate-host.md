# Handoff: accumulate-host child (2026-11-30)

## Merged to main
- #119 (context, write/checkpoint/yield), #133 (accumulation types), #128 (bless/assign/designate),
  #142 (new/upgrade/supervisor/eject), #151 (transfer/query/solicit/forget/provide), #153 (handler `F`).

## Open, and what is left
- **#165** "Regenerate lean/Generated after #121/#139": a one-line provenance-comment fix that makes main's
  "lean/Generated is up to date" check green again. Top priority: merge when green.
- **#160** Ψ_A gas facts: `Spec.Acc.psiA_gasUsed_le`, `psiA_xferW_le`, `dispatch_xferW`, `psiM_gas_inv`
  (branch `claude/psia-gas`, head 0b9f256). Main is merged in. Its only red check was main's Generated
  failure: after #165, re-run that job or merge main in, then merge.
- **#162** Conservation (branch `claude/conservation`, head 4b5b1d9; base main): `accumulate_total_le` and
  `accFits_of_total` under `BlockRoom`. `BlockRoom` excludes the case GP leaves undefined (id range full;
  F8, upstream note jam-lean v0.8.1-A77; Adam: final). Also `accPar_supply_le`, `accOne_runOut`, `stepOK`,
  `checkId_free*`, and `dispatch_debit_modified` (needs `hfresh`, which `RunInv2.fresh` discharges under
  `IdRoom`). Main moved again after the last merge. Merge main in: README rows keep the conservation
  wording on hbal/hsup/SeqFits and main's deposit discharge on hcap/RoundOK, and `Refines.lean` must keep
  main's imports. Merge on green.

## Notes
- Squash merges plus stacked branches: merge the old PR's final head first, then main
  (or `-s ours` when the trees are identical).
- After each merge, check main's CI. If it is red, stop and tell the parent.
