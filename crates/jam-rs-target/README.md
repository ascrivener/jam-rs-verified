# jam-rs-target

The JAM conformance-fuzzer target (jam-fuzzing fuzzer protocol v1) around jam-rs-verified's proved
block import. Published as `ghcr.io/ascrivener/jam-rs-verified`.

**Proved:** block import only. Each block is decoded by `jam_codec::decode_block` and imported by
`jam_block::import::import_block` (the headline theorem's entry point, with the proved crypto and
the proved interpreter as Ψ_M).

**Glue, not proved:** everything in this crate (about 1,300 lines with comments): the wire messages and framing,
the key-values ↔ `State` loading, the held states, ancestry and forks, the socket server. Keep it
small; import logic belongs in the proved crates.

See [docs/fuzz-target.md](../../docs/fuzz-target.md).
