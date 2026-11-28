# jam-codec: the serialization codec (GP v0.8.1 Appendix C)

`crates/jam-codec`, proved against jam-lean's `JAM.Codec` and the encoders of `JAM/Work.lean`.

| Rust (`crates/jam-codec`) | jam-lean | Theorem (`lean/Refines/JamCodec.lean`) |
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
| `HashSet::from_sorted` | strictly ascending in `compare` (the order of `OctetSet`) | `Refines.JamCodec.hashSet_from_sorted_spec` |
| `HashDict::from_sorted` | keys strictly ascending (the order of `OctetDict`) | `Refines.JamCodec.hashDict_from_sorted_spec` |

**What the theorems say.** Each encoder theorem says the function returns without panicking and
appends exactly jam-lean's encoding of the Rust value. Every encoder theorem assumes that the output
vector does not outgrow `usize::MAX`. The primitive specs `encode_nat_spec` and `encode_var_spec`
assume 9 spare slots for the length prefix; the `_fit` variants and the composite theorems assume
only that the whole encoding fits. Theorems over a type with a set or dictionary field also carry
the order hypotheses listed under **Preconditions to discharge** below. The decoder theorem has no
hypotheses: on every input, `decode_nat` returns what jam-lean's `decodeNat?` returns, the value and
next offset or `None` (no octet, too few octets, or a non-canonical encoding).

**Bridges.** `lean/Bridge/` reads each Rust value as the jam-lean term it stands for, and each
bridge is proved injective (`Bridge.<name>_injective`), so a theorem about the bridged value says
something about the Rust value itself. `hashSet` and `hashDict`, and the records holding them
(`refineContext`, `workReport`), read a `Vec` as an extensional set or dictionary, which forgets
order and duplicates; they are proved injective on strictly ascending values
(`Bridge.hashSet_injective_of_sorted`, `hashDict_injective_of_sorted`,
`refineContext_injective_of_sorted`, `workReport_injective_of_sorted`), which are exactly the values
the Rust API builds (see the preconditions table).

**Value ranges.** The Rust types use fixed-width integers where the paper uses bounded naturals, and
the theorems hold for every value of the Rust type. One field is wider than its paper range:
`ImportSpec::index` is a `u16`, while the paper bounds it by $2^{15}$. `importSpec_encode_refines`
holds for every `u16` (jam-lean's $\mathcal{E}_2$ also keeps the low 16 bits), but an index of $2^{15}$
or more is not a valid GP import: its encoding reads back as the other kind of root. The decoder,
when written, will reject such encodings, so decode-then-encode round-trips only valid imports.

**Preconditions to discharge.** A GP set is held in Rust as `HashSet`, a strictly ascending `Vec`
whose field is private: it is built only by the checked `HashSet::from_sorted` (or, later, a decoder).
A dictionary is held likewise as `HashDict`, in strictly ascending key order. jam-lean's sets and
dictionaries are extensional (`ExtTreeSet`, `ExtTreeMap`), so a theorem over a type with such a field
assumes the order, as a hypothesis:

| Hypothesis | Carried by | Status |
|---|---|---|
| `prerequisites` strictly ascending (`hsorted`) | `Refines.JamCodec.refineContext_encode_refines`, `workReport_encode_refines` | **Discharged for every `HashSet` built through the API**: `Refines.JamCodec.hashSet_from_sorted_spec` proves that `HashSet::from_sorted v` returns `Some v` exactly when `v` is strictly ascending in jam-lean's order (`compare` on octet sequences; `hash_lt_spec` shows the Rust comparison is that unsigned lexicographic order), else `None`; `HashSet::empty` is trivially ascending. Still to come: the proved `RefineContext` decoder, which will establish the order, so decode-then-encode needs no hypothesis. |
| `segment_root_lookup` keys strictly ascending (`hkeys`) | `Refines.JamCodec.workReport_encode_refines` | **Discharged for every `HashDict` built through the API**: `Refines.JamCodec.hashDict_from_sorted_spec`, likewise on keys. Still to come: the proved `WorkReport` decoder. |

The Rust field of `HashSet` and `HashDict` is private, so outside `jam-codec` the only ways to build
one are `from_sorted` and `empty` (and, later, the decoders). In Lean, Aeneas translates each as a
plain alias of `Vec`, so the hypotheses remain on the encoder theorems; the `from_sorted` theorems
discharge them for the values the Rust API can produce.

**Test vectors.** `crates/jam-vectors` checks the Rust encoders against the davxy codec vectors
(`scripts/fetch-vectors.sh`, tag v0.8.0 as pinned in jam-lean), tiny and full, for each type
implemented so far (`work_result_0`, `work_result_1`, `refine_context`, `work_item`, `work_report`).
