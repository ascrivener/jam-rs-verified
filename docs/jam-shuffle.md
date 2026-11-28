# jam-shuffle: the Fisher–Yates shuffle (GP Appendix F)

| Rust (`crates/jam-shuffle`) | jam-lean | Theorem (`lean/Refines/JamShuffle.lean`) |
|---|---|---|
| `jam_shuffle::shuffle` | `JAM.Shuffle.shuffle` ($\mathcal{F}$, GP F.1) | `Refines.JamShuffle.shuffle_spec` |

`shuffle_spec` says `shuffle` returns without panicking and equals jam-lean's $\mathcal{F}$, with no
hypotheses.
