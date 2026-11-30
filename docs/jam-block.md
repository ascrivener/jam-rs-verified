# jam-block

Block-level functions (GP v0.8.1 §5 and Appendix C), proved equal to jam-lean's definitions in
`lean/Refines/JamBlock/`. The file split with the block-import assembly:

- `src/encode.rs` and `lean/Refines/JamBlock/Encode.lean`: the hashes a block commits to;
- `src/{lib,state,import,known}.rs` (to come): the state, the chain and `import_block_with`.

## `header_hash`

`header_hash<H: Blake2b256>(h: &Header) -> Hash` is $\mathcal{H}(\mathcal{E}(\mathbf{H}))$: Blake2b-256 of
the full header encoding, seal included. It encodes with jam-codec's proved `Encode for Header`,
then hashes with the parameter.

**`Refines.JamBlock.header_hash_spec`**: for a `Blake2b256` instance with `HashRefines`, and a
header with `hfit`, `header_hash` returns, without panicking, `octets32 r = JAM.Header.hash (header h)`.

**`Refines.JamBlock.header_hash_blake2b`**: the same for the proved `jam_hash::Blake2b`, with no
hash hypothesis.

**Hypotheses.**
- `HashRefines inst.hash256`: discharged for `jam_hash::Blake2b` (`header_hash_blake2b`).
- `hfit : (header h).encode.length ≤ usize::MAX`: a physical bound (memory capacity), not
  discharged. jam-lean v0.8.1's `JAM/Constants.lean` and `JAM/BlockImport.lean` show no
  total-size limit, only per-component ones (tickets eq. 6.32, disputes eq. 10.2, preimages
  eqs. 12.35 and 12.38). `importBlockWith` computes and checks the hashes (H_P, H_X) before any
  component limit (`BlockImport.lean`, ahead of `disputesTransition`).

**Spec layer.** `Spec.BlockEncode.header_hash_eq`: `JAM.Header.hash h` is Blake2b-256 of
`h.encode`.

**Bridges.** `Bridge.header` (`header_injective`) and `Bridge.JamCollections.octets32`
(`octets32_injective`).

**What is not proved.** That a header's `extrinsic_hash` field equals the extrinsic's hash, or its
`parent` the parent's hash: those are checks of `importBlockWith`, in the assembly.

**Tests.** Unit tests (`src/tests.rs`): the hash covers the whole encoding, seal included, and
equals Blake2b-256 of the encoding. Difftest tag `header_hash`: random headers (as for jam-codec's
`header` tag), checked against both the generated `header_hash` and jam-lean's `JAM.Header.hash`.
