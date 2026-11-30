# jam-history: recent history and the accumulation-output belt (GP v0.8.1 §7, Appendix E)

| Rust (`crates/jam-history`) | jam-lean | Theorem (`lean/Refines/JamHistory.lean`) |
|---|---|---|
| `mmr_append` | `JAM.MMR.append keccak256` ($\mathcal{A}$, eq. `mmrappend`) | `mmr_append_spec` (witness `mmr_append_model`) |
| `super_peak` | `JAM.MMR.superPeak` ($\mathcal{M}_R$) | `super_peak_spec` (witness `super_peak_model`) |
| `encode_mmr` | `JAM.MMR.encode` ($\mathcal{E}_M$, eq. E.9; used by $T(\sigma)$'s $C(3)$) | `encode_mmr_spec` |
| `merkle_node` | `JAM.Merkle.node keccak256` ($N$, eq. `merklenode`) | `merkle_node_spec` |
| `merkle_root` | `JAM.Merkle.root keccak256` ($\mathcal{M}_B$, eq. `simplemerkleroot`) | `merkle_root_spec` (witness `merkle_root_model`) |
| `acc_output_item`, `acc_out_root` | $\mathcal{E}_4(s) \frown h$; `JAM.accOutRoot` (eq. `accoutbeltdef`) | `acc_output_item_spec`, `acc_out_root_spec` (witness `acc_out_root_model`) |
| `with_parent_root` | `JAM.Recent.withParentRoot` ($\beta_H^\dagger$, eq. `correctlaststateroot`) | `with_parent_root_spec` |
| `reported_map` | `Std.ExtTreeMap.ofList` of the reported packages ($\mathbf{p}$) | `reported_map_spec` |
| `keep_last` | the last $\mathsf{H}$ of $\beta_H^\dagger \frown [\text{entry}]$ | `keep_last_spec` |
| `recent_history_of` | `JAM.recentHistoryOf` ($\beta'$, eqs. `accoutbeltdef`, `recenthistorydef`) | `recent_history_of_spec` (witness `recent_history_of_model`) |

Each function returns `ok` and equals its jam-lean counterpart under the bridges.

**Keccak is a parameter.** The Rust takes Keccak-256 through jam-hash's trait `Keccak256`. The
theorems hold for every instance satisfying `Bridge.KeccakRefines`: it returns
`JAM.Keccak.keccak256` of its input, without panicking. `Bridge.keccakRefines_model` (jam-lean's
own Keccak) satisfies it, and each `*_model` corollary applies the theorem to that model. jam-hash's proved `Keccak` discharges the hypothesis by theorem
(`Refines.JamHash.Keccak.keccak_keccakRefines`), applied in `recent_history_of_keccak`.

**Hypotheses.**
- `hr` / `hbelt : belt.length < usize::MAX` (`mmr_append_spec`, `recent_history_of_spec`). This is a
  capacity bound: appending may add a peak. It is to be discharged at block-import assembly.
  `mmr_append_length` (from `Spec.History.append_length_le`) proves each append adds at most one
  peak, so a belt that has taken $k$ appends from empty has at most $k$ peaks, and the bound holds
  for any chain of fewer than `usize::MAX` blocks.
- `ItemsSmall v`: every item is at most $2^{30}$ octets (`merkle_root_spec`, `merkle_node_spec`). It
  keeps the node messages $\mathtt{\$node} \frown N \frown N$ within `usize`. `acc_out_root_spec`
  discharges it (its items are 36 octets), so the block-import path does not carry it.
- `params.recentHistoryLen = recent_len` (`recent_history_of_spec`). This names the parameter.
  `recent_history_of_model` applies the theorem at `JAM.Params.tiny` ($\mathsf{H} = 8$).

**Bridges** (`lean/Bridge/JamHistory.lean`). Each is field by field and computes nothing:
- `mmr` (`mmr_injective`);
- `Bridge.recentBlock` for `jam_codec::RecentBlock`, the shared type (`recentBlock_injective_of_inv`,
  `lean/Bridge/JamCodec.lean`). Its `reported` map goes through
  `Bridge.JamCollections.sortedMap`, jam-lean's `ofList` of the entries. That is injective under
  the map invariant `MapInv`, which the map API keeps. `recent_history_of_spec` proves every output
  entry carries `MapInv` when the input entries do; the new entry's map is built by `reported_map`;
- `historyInput` (`historyInput_injective`);
- `reported` (`reported_injective`);
- `accOutput` (`accOutput_injective`).

**$\mathbf{p}$ is built by insertion.** jam-lean's new entry holds `ofList` of the guarantees' (package,
segment root) pairs, where a later pair for the same package wins. The Rust inserts each pair into an
empty `SortedMap` in order. `reported_map_spec` proves the two are equal through
`Std.ExtTreeMap.ofList_eq_foldl` and jam-collections' proved `sortedMap_insert_spec`. The map's
capacity bound is discharged inside the proof.

**Not proved.**
- Keccak itself.
- The formation of $\beta_H^\dagger$ from $\mathbf{H}_R$ inside `importBlockWith` beyond
  `with_parent_root`.
- The capacity bound above.

**Tests.**
- The unit tests compare against recursive transcriptions of the paper, using a toy hash.
- The differential test (`hist_append`, `hist_super`, `hist_root`, `hist_acc`, `hist_mmr_enc`) uses the same toy hash
  on both sides; Keccak is a parameter.
- The transition has no rejection paths.
