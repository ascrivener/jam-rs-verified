# Handoff: accumulate-host child (2026-11-30)

## Merged to main
- #119 (context, write/checkpoint/yield), #133 (accumulation types), #128 (bless/assign/designate),
  #142 (new/upgrade/supervisor/eject), #151 (transfer/query/solicit/forget/provide), #153 (handler `F`).

- #160 (squash 3a62ceb): Ψ_A gas facts `Spec.Acc.psiA_gasUsed_le`, `psiA_xferW_le`, `psiA_provisions_le`
  (and `psiA_provisions_gas`: 3980 · |p| ≤ gas used), via `dispatch_xferW`, `dispatch_lists`, `psiM_gas_inv`.
- #162 (squash 90d4253): conservation, `accumulate_total_le` and `accFits_of_total` under `BlockRoom`
  (excludes the case GP leaves undefined: id range full; F8, upstream note jam-lean v0.8.1-A77; Adam: final).
  Also `accPar_supply_le`, `accOne_runOut`, `stepOK`, `checkId_free*`, `dispatch_debit_modified` (its
  `hfresh` is discharged by `RunInv2.fresh` under `IdRoom`).
- #165 closed, superseded by #167 (same Generated fix).

## Open
Nothing. No open PRs or unpushed work from this child.

## Notes
- Squash merges plus stacked branches: merge the old PR's final head first, then main
  (or `-s ours` when the trees are identical).
- After each merge, check main's CI. If it is red, stop and tell the parent.
