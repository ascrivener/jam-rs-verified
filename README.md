# jam-rs-verified

Provably correct Rust components of a JAM node, proved equal to the Lean model
[jam-lean](https://github.com/ascrivener/jam-lean) (Gray Paper v0.8.1).

The Rust code is written in a provable style. [Aeneas](https://github.com/AeneasVerif/aeneas)
(with Charon) translates it into pure Lean functions, and Lean theorems prove those functions equal
to jam-lean's definitions. The long-term target is jam-lean's state-transition function, with
cryptography kept as a parameter.

**Status:** toolchain spike done. The pipeline (Rust → Charon → Aeneas → Lean, proof against
jam-lean) runs end to end in CI. Proved so far:

| Rust (`crates/`) | jam-lean | Theorem (`lean/Refines/`) |
|---|---|---|
| `jam_codec::encode_fixed` | `JAM.Codec.fixed` ($\mathcal{E}_l$) | `Refines.JamCodec.encode_fixed_spec` |
| `jam_codec::encode_nat` | `JAM.Codec.nat` ($\mathcal{E}$) | `Refines.JamCodec.encode_nat_spec` |
| `jam_codec::encode_var` | `JAM.Codec.var` ($\mathcal{E}(\updownarrow b)$) | `Refines.JamCodec.encode_var_spec` |
| `jam_codec::encode_seq` | `JAM.Codec.seq e`, for any `Encode` instance refining `e` | `Refines.JamCodec.encode_seq_spec` |
| `jam_codec::encode_var_seq` | `JAM.Codec.varSeq e`, likewise | `Refines.JamCodec.encode_var_seq_spec` |
| `impl Encode for u32` | $\mathcal{E}_4$ | `Refines.JamCodec.u32_encode_refines` |
| `jam_codec::decode_nat` | `PVM.Blob.decodeNat?` ($\mathcal{E}^{-1}$) | `Refines.JamCodec.decode_nat_spec` |
| `impl Encode for WorkResult` | `JAM.WorkResult.encode` ($O$) | `Refines.JamCodec.workResult_encode_refines` |
| `impl Encode for WorkDigest` | `JAM.WorkDigest.encode` | `Refines.JamCodec.workDigest_encode_refines` |
| `impl Encode for RefineContext` | `JAM.RefineContext.encode` | `Refines.JamCodec.refineContext_encode_refines` |
| `impl Encode for WorkItem` (with `ImportSpec`, `ExtrinsicSpec`) | `JAM.WorkItem.encode` | `Refines.JamCodec.workItem_encode_refines` |
| `impl Encode for AvailabilitySpec` | `JAM.AvailabilitySpec.encode` | `Refines.JamCodec.availabilitySpec_encode_refines` |
| `impl Encode for WorkReport` | `JAM.WorkReport.encode` | `Refines.JamCodec.workReport_encode_refines` |
| `jam_pvm::sext` | `PVM.Num.sext` ($\mathcal{X}_n$) | `Refines.JamPvm.sext_spec` |
| `jam_pvm::zeta` | `PVM.Program.zeta` ($\zeta$) | `Refines.JamPvm.zeta_spec` |
| `jam_pvm::mask_ext` | `PVM.Program.maskExt` | `Refines.JamPvm.mask_ext_spec` |
| `jam_pvm::skip` | `PVM.Program.skip` | `Refines.JamPvm.skip_spec` |
| `jam_pvm::read_le` | `PVM.Program.zetaLE` | `Refines.JamPvm.read_le_spec` |
| `jam_pvm::imm_at` | `PVM.Program.immAt` | `Refines.JamPvm.imm_at_spec` |
| `jam_pvm::instr::format_of`, `*_op_of` | `PVM.formatOf?`, `PVM.*Op.ofOpcode?` (opcode tables) | `Refines.JamPvm.format_of_spec`, `*_op_of_spec` |
| `jam_pvm::instr::offset_at` | `PVM.Program.offsetAt` | `Refines.JamPvm.offset_at_spec` |
| `jam_pvm::instr::decode` | `PVM.Program.decode` (all 13 formats) | `Refines.JamPvm.decode_spec` |

Each encoder theorem says the function returns without panicking and appends exactly jam-lean's
encoding, given only that the output vector does not outgrow `usize::MAX`. The decoder theorem has
no hypotheses: on every input, `decode_nat` returns what jam-lean's `decodeNat?` returns, the value
and next offset or `None` (no octet, too few octets, or a non-canonical encoding). The composite
encoders need only that their whole encoding fits in the output vector.

**Preconditions to discharge.** A GP set is held in Rust as `HashSet`, a strictly ascending `Vec`
whose field is private: it is built only by the checked `HashSet::from_sorted` (or, later, a decoder).
A dictionary is held likewise as `HashDict`, in strictly ascending key order. jam-lean's sets and
dictionaries are extensional (`ExtTreeSet`, `ExtTreeMap`), so a theorem over a type with such a field
assumes the order, as a hypothesis:

| Hypothesis | Carried by | To be discharged by |
|---|---|---|
| `prerequisites` strictly ascending (`hsorted`) | `Refines.JamCodec.refineContext_encode_refines`, `workReport_encode_refines` | the proved `RefineContext` decoder, which will establish the order, so decode-then-encode needs no hypothesis; and a proof that `HashSet::from_sorted` returns `Some` only on ascending input |
| `segment_root_lookup` keys strictly ascending (`hkeys`) | `Refines.JamCodec.workReport_encode_refines` | the proved `WorkReport` decoder; and a proof that `HashDict::from_sorted` returns `Some` only on ascending keys |
| `Bridge.HashRefines` on the `Hasher` instance: its `hash256` returns `JAM.Blake2b.hash256` of every input, without panicking | `Refines.JamShuffle.seq_from_hash_spec`, `Refines.JamShuffle.shuffle_hash_spec` | the Blake2b implementation a node plugs in, which is trusted, not proved (see below). The hypothesis is satisfiable: `Bridge.hashRefines_model` gives an instance (jam-lean's own hash) and `Refines.JamShuffle.shuffle_hash_model` applies the theorem to it |

**Test vectors.** `crates/jam-vectors` checks the Rust encoders against the davxy codec vectors
(`scripts/fetch-vectors.sh`, tag v0.8.0 as pinned in jam-lean), tiny and full, for each type
implemented so far (`work_result_0`, `work_result_1`, `refine_context`, `work_item`, `work_report`).

The PVM theorems (GP Appendix A) say the function returns without panicking and computes
jam-lean's value, for every input (`read_le`, `imm_at`, `offset_at`: operands of at most 8
octets). `decode` returns jam-lean's `Program.decode` at every index of every program, read through
`Bridge.Pvm.Instr.toLean`.

**Layout.** `crates/` is the Cargo workspace. `lean/` is the Lean project (Lean v4.36.0) that requires
jam-lean and Aeneas at pinned commits: `Generated/` is Aeneas output, `Spec/` characterises jam-lean's functions (the only part of jam-lean the proofs use), `Bridge/` relates Aeneas's types
to jam-lean's, `Refines/` holds the theorems, and `AxiomCheck.lean` checks that every theorem uses only
`propext`, `Classical.choice` and `Quot.sound`. `tools/aeneas-pin` pins Aeneas, Charon and the rustc
nightly; `scripts/extract.sh` regenerates `lean/Generated` (CI fails if the result differs).

**What is proved and what is trusted.** Theorems relate the Aeneas translation of the Rust source
to jam-lean. The Rust compiler (rustc/LLVM), Charon's reading of Rust, Aeneas's translation and
Aeneas's models of the Rust standard library are trusted, not proved. So is cryptography: the Rust
takes hashes through traits, and the theorems assume the implementation computes jam-lean's function
(`Bridge.HashRefines`). The implementation used in tests and the differential test, the `blake2`
crate, is trusted and tested (the differential test checks it against jam-lean's Blake2b), not
proved.

**Differential tests.** The trusted base is also tested. `crates/jam-difftest` runs the compiled Rust
functions on boundary and pseudo-random inputs, and `lean/DiffTest.lean` runs the executable Lean that
Aeneas generated from them on the same inputs. CI fails on any difference. This guards rustc, Charon,
Aeneas and its standard-library models empirically, on the tested inputs only; it is evidence, not
proof.

## jam-shuffle (GP Appendix F)

| Rust (`crates/jam-shuffle`) | jam-lean | Theorem (`lean/Refines/JamShuffle.lean`) |
|---|---|---|
| `jam_shuffle::shuffle` | `JAM.Shuffle.shuffle` ($\mathcal{F}$, GP F.1) | `Refines.JamShuffle.shuffle_spec` |
| `jam_shuffle::seq_from_hash` | `JAM.Shuffle.seqFromHash` ($\mathcal{Q}_l$, GP F.3), for any `Hasher` refining $\mathcal{H}$ | `Refines.JamShuffle.seq_from_hash_spec` |
| `jam_shuffle::shuffle_hash` | `JAM.Shuffle.shuffleHash` ($\mathcal{F}(\mathbf{s}, h)$, GP F.3), likewise | `Refines.JamShuffle.shuffle_hash_spec` |

`shuffle_spec` says `shuffle` returns without panicking and equals jam-lean's $\mathcal{F}$, with no
hypotheses. Its entropy is a `u32` slice, so it covers jam-lean's $\mathcal{F}(\mathbf{s}, \mathbf{r})$
for every $\mathbf{r}$ whose entries are below $2^{32}$, which is what $\mathcal{Q}_l$ produces.

**Hashes are parameters.** The Rust takes the hash through the trait `jam_shuffle::Hasher`, and
`seq_from_hash_spec` and `shuffle_hash_spec` assume the instance computes jam-lean's function: they
hold for every `Hasher` whose `hash256` returns, on every input and without panicking, exactly
`JAM.Blake2b.hash256` (`Bridge.HashRefines`, `lean/Bridge/Hash.lean`), and for every `h` with
`|h| + 4 ≤ usize::MAX`. The hypothesis is consistent: `Spec.Blake2b.hash256_size` proves
$\mathcal{H}$ always yields 32 octets, and `Bridge.hashRefines_model` is an instance satisfying it.
No Blake2b implementation is verified here. The tests use the `blake2` crate
(a dev-dependency); the differential test checks it against jam-lean's Blake2b. `cargo test` runs
the davxy shuffle vectors (v0.8.0, vendored in `crates/jam-shuffle/tests/vectors`).

Licensed under the [Apache License 2.0](LICENSE).
