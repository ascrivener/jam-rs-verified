# jam-codec: the serialization codec (GP v0.8.1 Appendix C)

`crates/jam-codec`, proved against jam-lean's `JAM.Codec`, `PVM.Blob` and the encoders of
`JAM/Work.lean`.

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
| `HashSet::as_slice` | `(Bridge.hashSet s).toList`, the elements in ascending order (under `hsorted`) | `Refines.JamCodec.hashSet_as_slice_spec` |
| `HashDict::as_slice` | `(Bridge.hashDict d).toList`, the entries in ascending key order (under `hkeys`) | `Refines.JamCodec.hashDict_as_slice_spec` |

**What the theorems say.** Each encoder theorem says the function returns without panicking and
appends exactly jam-lean's encoding of the Rust value. Every encoder theorem assumes that the output
vector does not outgrow `usize::MAX`. The primitive specs `encode_nat_spec` and `encode_var_spec`
assume 9 spare slots for the length prefix; the `_fit` variants and the composite theorems assume
only that the whole encoding fits. Theorems over a type with a set or dictionary field also carry
the order hypotheses listed in the README's **Preconditions to discharge** table. The decoder
theorem has no hypotheses: on every input, `decode_nat` returns what jam-lean's `decodeNat?`
returns, the value and next offset or `None` (no octet, too few octets, or a non-canonical
encoding).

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

**Sets and dictionaries.** A GP set is held in Rust as `HashSet`, a strictly ascending `Vec` whose
field is private: it is built only by the checked `HashSet::from_sorted` (or, later, a decoder). A
dictionary is held likewise as `HashDict`, in strictly ascending key order. jam-lean's sets and
dictionaries are extensional (`ExtTreeSet`, `ExtTreeMap`), so a theorem over a type with such a field
assumes the order, as a hypothesis (see the preconditions table). The `from_sorted` theorems discharge
it for every value the Rust API builds: in Lean, Aeneas translates each newtype as a plain alias of
`Vec`, so the hypotheses remain on the encoder theorems.

**Test vectors.** `crates/jam-vectors` checks the Rust encoders against the davxy codec vectors
(`scripts/fetch-vectors.sh`, tag v0.8.0 as pinned in jam-lean), tiny and full, for each type
implemented so far (`work_result_0`, `work_result_1`, `refine_context`, `work_item`, `work_report`).

**Mutation testing.** `cargo mutants` (the `mutants` workflow) leaves 5 surviving mutants in this
crate. All five are equivalent: they cannot change any result.
- `hash_lt`, `<` → `<=` in `return a[i] < b[i]`. That line runs only when `a[i] != b[i]`, where the
  two agree.
- `decode_nat`'s two canonicity checks, the length check `enc.len() != n + 1` and `eq_at`, each
  reject exactly the non-canonical inputs on their own. If the decoded length matches, `x` lies in
  the band its prefix octet names, so its encoding is the input octets; if it doesn't, the first
  octets already differ in their leading ones. So weakening either check changes nothing. The
  mutants are `eq_at` → `true`, `eq_at`'s `<` → `==` or `>`, and `||` → `&&`. This was checked by
  brute force over every input of up to 3 octets, plus random longer ones. `decode_nat_spec`
  covers the function as written, with both checks.

Every other mutant is caught by a Rust test. Each rejection path has a test that only it catches,
except non-canonical `decode_nat` input: no test can separate the two checks above, since both
reject the same inputs.

## Guarantees, assurances and availability assignments

Block and state entries that the assurances, guarantees and disputes transitions read
(jam-lean `JAM/Block.lean`, `JAM/Disputes.lean`):

| Rust | jam-lean | Encoding | Theorem |
|---|---|---|---|
| `Credential` | `(Nat × Blob)` | $\mathcal{E}_2(v) \frown s$ | `credential_encode_refines` |
| `Guarantee` | `Guarantee` | `Guarantee.encode` | `guarantee_encode_refines` (under `ReportSorted`) |
| `Assurance` | `Assurance` | `Codec.bits f ++ fixed 2 v ++ blob s` (an element of `encodeAssurances`) | `assurance_encode_refines` |
| `AvailAssignment` | `AvailAssignment` | `g.encode ++ fixed 4 t` (an entry of ρ in `JAM/State.lean`) | `availAssignment_encode_refines` (under `ReportSorted`) |
| `encode_bits` | `Codec.bits` | ⌈n/8⌉ octets, least significant bit first | `encode_bits_spec` |

The bridges `credential`, `guarantee`, `assurance`, `availAssignment` are field-by-field; injective:
`credential_injective`, `assurance_injective`, and `guarantee_injective_of_sorted`,
`availAssignment_injective_of_sorted` under `ReportSorted` (the report's order invariants, which
the `HashSet`/`HashDict` constructors establish). `bits_octet` computes `8 * k` and indexes
`8 * k + i` only below `bs.len()`, so no index arithmetic can overflow for any input length.

## The header (GP §5, Appendix C)

| Rust (`crates/jam-codec`) | jam-lean (`JAM/Block.lean`) | Theorem (`lean/Refines/JamCodec.lean`) |
|---|---|---|
| `ValidatorKeys`, `Ticket` (`Encode`) | the epoch marker's key pairs, `Ticket.encode` | the `ValidatorKeys` and `Ticket` encode refinements |
| `encode_epoch_mark` | `encodeEpochMark` ($\mathcal{E}_E$) | `encode_epoch_mark_spec` |
| `encode_winners_mark` | `opt (seq Ticket.encode)` ($\text{¿}\mathbf{H}_W$) | `encode_winners_mark_spec` |
| `Header::encode_unsigned` | `Header.encodeUnsigned` ($\mathcal{E}_U$) | `header_encode_unsigned_spec` |
| `Header` (`Encode`) | `Header.encode` | **`header_encode_refines`** |

No hypotheses: `slot: u32` and `author_index: u16` are exactly the ranges jam-lean's `fixed 4` and
`fixed 2` encode, and the signatures are `[u8; 96]`. The bridges `Bridge.validatorKeys`,
`Bridge.epochMark`, `Bridge.ticket` and `Bridge.header` are field by field and proved injective
(`validatorKeys_injective`, `epochMark_injective`, `ticket_injective`, `header_injective`). These
encoders are what block import hashes for $\mathbf{H}_P$ (`JAM.Header.hash`). `cargo test` checks the
davxy `header_0`/`header_1` vectors (tiny and full); the difftest (`header` cases) checks random headers
with and without each marker. Ported from an earlier, unmerged branch (`claude/codec-header`).

## The extrinsic and the block (GP v0.8.1 Appendix C)

Types (`src/lib.rs`):
- `Extrinsic {tickets, preimages, guarantees, assurances, disputes}`;
- `Block {header, extrinsic}`;
- `TicketProof {attempt, proof: [u8; 784]}`;
- `Preimage {requester, blob}`;
- the disputes types `Judgment`, `Verdict`, `Culprit`, `Fault` and `Disputes`;
- `encode_bool` ($\mathcal{E}(0)$ or $\mathcal{E}(1)$).

Each encoder mirrors jam-lean's (`JAM/Block.lean`):
- $\mathcal{E}_D$ writes the verdicts (each with its votes length-prefixed), culprits and faults, each
  sequence length-prefixed.
- $\mathcal{E}(\mathbf{E})$ is $\mathcal{E}_T \frown \mathcal{E}_P \frown \mathcal{E}_G \frown \mathcal{E}_A \frown \mathcal{E}_D$.
- $\mathcal{E}(\mathbf{B})$ is the header's encoding then the extrinsic's.

Theorems (`lean/Refines/JamCodec/Extrinsic.lean`):
- **`disputes_encode_refines`**: `Encode for Disputes` appends jam-lean's `Disputes.encode` of the
  bridged extrinsic. It is built from `judgment_encode_refines`, `verdict_encode_refines`,
  `culprit_encode_refines` and `fault_encode_refines`. No hypothesis beyond the output fitting.
- **`ticketProof_encode_refines`**, **`preimage_encode_refines`**: the element encoders of
  `encodeTickets` and `encodePreimages`.
- **`extrinsic_encode_refines`**, **`block_encode_refines`**: `Encode for Extrinsic` / `Block`
  append jam-lean's `Extrinsic.encode` / `Block.encode`, for an extrinsic with
  `Bridge.ExtrinsicSorted`, which says every guaranteed report carries `ReportSorted`. That is the
  guarantee encoder's hypothesis, established by the `HashSet`/`HashDict` constructors (for a block from the network,
  undischarged until the block decoder establishes it).
- `encode_var_seq_spec_fit_on` is `encode_var_seq_spec_fit` for an element encoder that refines only
  on elements satisfying a predicate. It is used for the guarantees.

Bridges (`lean/Bridge/JamCodec.lean`), each field by field:
- `preimageItem` (to jam-lean's `Preimage`), with `preimageItem_injective`;
- `ticketProof`, with `ticketProof_injective`;
- `extrinsic` and `block`, injective under `ExtrinsicSorted` (`extrinsic_injective_of_sorted`,
  `block_injective_of_sorted`, via `map_injective_on`).

Difftest: tags `extrinsic` and `block` (`crates/jam-difftest/src/block.rs`, `lean/DiffTest/JamBlock.lean`).

## Decoding the header (GP Appendix C, $\mathcal{E}^{-1}$)

| Rust (`crates/jam-codec`) | jam-lean (`JAM/Decode.lean`, `JAM/Block.lean`) | Theorem (`lean/Refines/JamCodec/Decode.lean`) |
|---|---|---|
| `bytes_at`, `byte_at`, `fixed_at` | `Decoder.bytes`, `byte`, `fixed` | `bytes_at_spec`, `byte_at_spec`, `fixed_at_spec` |
| `seq_len_at` | the length prefix of `varSeq` (`nat`, then the length check) | `seq_len_at_spec` |
| `ticket_at`, `validator_keys_at` | `Ticket.decode`, a key pair | `ticket_at_spec`, `validator_keys_at_spec` |
| `epoch_mark_at` | `decodeEpochMark` ($\mathcal{E}_E^{-1}$) | `epoch_mark_at_spec` |
| `winners_mark_at` | `opt (seqN E Ticket.decode)` | `winners_mark_at_spec` |
| `var_hashes_at` | `varSeq (bytes 32)` | `var_hashes_at_spec` |
| `header_at` | `Header.decode p` at an offset | `header_at_spec` |
| `decode_header` | `Decoder.run (Header.decode p)` | **`decode_header_spec`** |

Each `*_at` function reads one term at an offset and returns it with the next offset, or `None`;
its theorem says it agrees with jam-lean's decoder run at the same offset (`Spec.Decode.at?`,
which forgets jam-lean's error message). `decode_header` accepts only if the header ends exactly at
the end of the input, as `Decoder.run` does. The one hypothesis, `p.epochLen = epoch_len`, names the
parameters (`decode_header_tiny` applies it at `Params.tiny`). The refinement proofs use jam-lean's
decoder only through the characterisation lemmas `Spec.Decode.at?_*` (`lean/Spec/Decode.lean`).

Because jam-lean's decoders are canonical (`decodeNat?` re-encodes the value and compares it with
what it read), a decoded term re-encodes to exactly the octets it was read from, in length:
`Spec.Decode.encLen_header`. So a decoded header's `(header h).encode` is as long as the input
(`decode_header_encode_length`) and fits in a `usize` (`decode_header_hfit`), which discharges
`hfit` of `Refines.JamBlock.header_hash_spec` for every decoded header.

**Not proved:** that `decode_header` accepts every encoding (encode-then-decode completeness); only
that it agrees with jam-lean's decoder on every input.

Tests (`cargo test`): a round trip, also at an offset; every truncation rejected; a trailing octet
rejected (only the end check catches it); bad epoch and winners discriminators; the epoch length
used for the winners marker; a length prefix beyond the input. The `seq_len_at` length check is an
equivalent mutant: the element reads' own bounds checks reject the same inputs, as in jam-lean,
whose `varSeq` has the same redundant check. The difftest (`decode_header` cases) runs valid
encodings and, for each, a truncation, a flipped bit, a trailing octet or a wrong epoch length.


## Decoding the extrinsic and the block (GP Appendix C, $\mathcal{E}^{-1}$)

| Rust (`crates/jam-codec`) | jam-lean (`JAM/Decode.lean`, `JAM/Block.lean`) | Theorem (`lean/Refines/JamCodec/DecodeExtrinsic.lean`) |
|---|---|---|
| `DecodeAt` (trait), `seq_at`, `var_seq_at` | `seqN n d`, `varSeq d` | `seq_at_loop_spec`, `var_seq_at_spec` (once, for any element decoder: `DecSpec`) |
| `var_at`, `bool_at`, `bits_at` | `var`, `bool`, `bits n` | `var_at_spec`, `bool_at_spec`, `bits_at_spec` |
| `hash_set_at`, `hash_dict_at` | `varHashSet`, `varHashDict` (strictly ascending) | `hash_set_at_spec`, `hash_dict_at_spec` |
| `refine_context_at`, `work_result_at`, `availability_spec_at`, `WorkDigest` | `RefineContext.decode`, `WorkResult.decode`, `AvailabilitySpec.decode`, `WorkDigest.decode` | `refine_context_at_spec`, `work_result_at_spec`, `availability_spec_at_spec`, `workDigest_decode_at_spec` |
| `work_report_at` | `WorkReport.decode`, core index below $2^{16}$ | `work_report_at_spec` |
| `Guarantee`, `Credential` | `Guarantee.decode`, a credential | `guarantee_decSpec`, `credential_decode_at_spec` |
| `assurance_at`, `assurances_at` | `decodeAssurances p` ($\mathcal{E}_A^{-1}$, C bits each) | `assurance_at_spec`, `assurances_at_spec` |
| `TicketProof`, `Preimage`, `Judgment`, `Verdict`, `Culprit`, `Fault`, `disputes_at` | `decodeTickets`, `decodePreimages`, `Disputes.decode` | `ticketProof_decode_at_spec`, …, `disputes_at_spec` |
| `extrinsic_at`, `block_at` | `Extrinsic.decode p`, `Block.decode p` at an offset | `extrinsic_at_spec`, `block_at_spec` |
| `decode_extrinsic`, `decode_block` | `Decoder.run (Extrinsic.decode p)`, `Decoder.run (Block.decode p)` | **`decode_extrinsic_spec`**, **`decode_block_spec`** |

As for the header: each `*_at` reads one term at an offset and agrees with jam-lean's decoder run
there (`Spec.Decode.at?`), and `decode_extrinsic` / `decode_block` accept only if the term ends at
the end of the input. Sequences of every element type are read by one generic loop over the
`DecodeAt` trait, proved once. The hypotheses name the parameters: `p.coreCount = core_count` (and
`p.epochLen = epoch_len` for the block); `decode_extrinsic_tiny`, `decode_block_tiny` apply them at
`Params.tiny`.

**One stated divergence.** The Rust work report holds its core index in a `u16`, so `work_report_at`
rejects a core index of $2^{16}$ or more, which jam-lean's `WorkReport.decode` reads as any natural.
The theorems for terms containing reports therefore say the Rust decoder returns jam-lean's result
*filtered* by "every core index is below $2^{16}$" (`Option.filter`, `Spec.Decode.CoresFit` for the
extrinsic), and `extrinsic_decode_rejects_wide` says an extrinsic jam-lean accepts with a wider core
index is rejected. No valid block is affected: jam-lean's reports transition rejects a core index
of C or more (`badCoreIndex`), and `ParamsOK.coreBound` requires C < $2^{16}$.

Every extrinsic the decoder returns carries `Bridge.ExtrinsicSorted` (its reports' sets and
dictionaries are built by the checked constructors), the hypothesis of
`Refines.JamBlock.extrinsic_hash_spec`. Its other hypothesis, `hfit`, follows from decoding too:
a decoded extrinsic re-encodes to exactly its input's length (`Spec.Decode.encLen_extrinsic`,
`decode_extrinsic_encode_length`), the extrinsic hash's parts total at most eight times the
encoding (`Spec.Decode.hashParts_length_le`: each preimage of at least 5 octets becomes 36 octets,
each report a 32-octet hash), so from at most `usize::MAX / 9` octets (a physical bound) the parts
and the encoding fit in a `usize` (`decode_extrinsic_hfit`).

**Not proved:** that `decode_extrinsic` / `decode_block` accept every encoding (encode-then-decode
completeness); only that they agree with jam-lean's decoder on every input, up to the filter.

Tests (`cargo test`): round trips of an empty and a full extrinsic, and of blocks, also at an
offset; every truncation rejected; a trailing octet rejected (only the end check catches it); the
core count used for the bit fields. One test per rejection path, each caught by that check alone: a
`var` length beyond the input, a Boolean octet other than 0 or 1, a set padding bit, an unsorted set,
unsorted dictionary keys, a work-result discriminator of 7, and a core index of $2^{16}$ (with
$2^{16} - 1$ accepted). The difftest (`decode_extrinsic`, `decode_block` cases) runs valid encodings
and, for each, a truncation, a flipped bit, a trailing octet, a wrong core count or a wrong epoch
length.
