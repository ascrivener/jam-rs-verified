# jam-work: accumulation's work types (GP v0.8.1 §12, Appendix C)

The work-report types themselves (`WorkReport`, `WorkDigest`, `WorkResult`, …) are jam-codec's.
This crate holds only what jam-codec lacks and accumulation needs:
- the chain parameters `Params` (for `fetch` case 0);
- the operand tuple $\mathbb{U}$;
- the deferred transfer;
- the accumulation input $\mathbb{U} \cup \defxfer$;
- one service's accumulation statistics `AccStat`, which the statistics STF reads.

| Rust (`crates/jam-work`) | jam-lean | Theorem (`lean/Refines/JamWork.lean`, namespace `Refines.JamWork`) |
|---|---|---|
| `Params::encode` | `JAM.Params.encode` (fetch case 0, 122 octets) | `params_encode_spec` (groups: `encode_deposits_spec`, `encode_gas_spec`, `encode_limits_spec`, `encode_sizes_spec`) |
| `impl Encode for OperandTuple` | `JAM.OperandTuple.encode` | `operand_encode_refines` |
| `impl Encode for DeferredTransfer` | `JAM.DeferredTransfer.encode` | `transfer_encode_refines` |
| `impl Encode for AccumulateInput` | `JAM.AccumulateInput.encode` | `input_encode_refines` |

Each theorem says the encoder returns without panicking and appends exactly jam-lean's encoding of
the bridged value (`EncodeRefines`, as for jam-codec's encoders). The only hypothesis is that the
output fits in `usize::MAX`.

**Bridges** (`lean/Bridge/JamWork.lean`), all logic-free (field by field, or constructor by
constructor), lossless, and proved injective:
- `paramsOf` (`paramsOf_injective`);
- `operandOf` (`operandOf_injective`): hashes via `Bridge.ablob`, the trace via `Bridge.vblob`, the
  result via jam-codec's `Bridge.workResult`;
- `transferOf` (`transferOf_injective`);
- `inputOf` (`inputOf_injective`);
- `accStatOf` (`accStatOf_injective`): `AccStat` as jam-lean's `Nat × AccStat`.

**Widths.** Gas and deposit parameters, amounts and gas limits are `u64`; the other parameters,
service ids and statistics counts are `u32`. The bridges read each value as its `Nat`. Two-octet
fields of `Params.encode` truncate as $\mathcal{E}_2$ does in jam-lean, so values $\ge 2^{16}$ encode
identically on both sides (a test covers this).

**Open.** `AccStat::gas` is `u64`, but jam-lean's $G$ is an unbounded sum of gas used, and the
block's gas can exceed $2^{64}$ (finding F1). Whether `gas` must widen to `u128`, or a bound holds,
is decided when the accumulation STF is proved.

**Tests.** `cargo test -p jam-work` checks each encoding's layout and the $\mathcal{E}_2$ truncation.
The difftest module (`crates/jam-difftest/src/work.rs`, `lean/DiffTest/JamWork.lean`) encodes
random parameters, operand tuples (every work-result case) and transfers on both sides.

No JAM implementation other than jam-lean was consulted.
