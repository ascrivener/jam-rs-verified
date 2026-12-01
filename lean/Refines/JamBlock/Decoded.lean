import Refines.JamBlock.Wrapper
import Refines.JamCodec.DecodeExtrinsic
import Spec.BlockDecodeLen

/-! # Block import of a block the Rust decoder returned

`Refines.JamBlock.Wrapper.import_block_spec_interp` takes a Rust `Block` and assumes five things about it
that a block received from the network gets from decoding: `BlockSorted b` (`hsort`), the block's own
header in `hfit`, `hxparts`, `hu` and `hgfit`. Here `b` is what `jam_codec::decode_block` returned for
the input slice `bs`, and those five follow from decoding (`Refines.JamCodec.decode_block_spec`) and
one physical bound on the input, `hcap : 9 * |bs| ≤ usize::MAX`:

* `hsort`: `decode_block_spec` (every block it returns has an `ExtrinsicSorted` extrinsic);
* the block's header in `hfit` and `hgfit`: the encodings are parts of the block's, which is exactly
  `bs` (`decode_block_encode_length`), and a slice is at most `usize::MAX` octets;
* `hxparts`: the extrinsic hash's parts are at most eight times the extrinsic's encoding
  (`Spec.Decode.hashParts_length_le`), so parts plus encoding are at most `9 * |bs|`;
* `hu`: the unsigned header is a prefix of the header's encoding, and a Rust header encodes to at
  least 96 octets (`header_encodeUnsigned_ge`), so the unsigned header plus 300 is at most `9 * |bs|`.

`import_block_spec_decoded` is the result: `import_block_spec_interp` with those five replaced by
`decode_block bs e c = ok (some b)`, the decoder's parameters `he`, `hc` and `hcap`. The decoder reads
no other parameter: `decode_block_spec` holds for every `p` with `p.epochLen = e` and `p.coreCount = c`.
The witness `witness_decoded` applies it to the octets of a block the decoder accepts (`b1`). -/

open Aeneas Aeneas.Std Result jam_block Bridge Bridge.Block Spec.BlockImportClosed

namespace Refines.JamBlock.Decoded

open Refines.JamBlock.Wrapper

/-- A fixed-size array's octets have the array's length. -/
theorem ablob_size {n : Usize} (a : Std.Array Std.U8 n) : (ablob a).size = n.val := by
  simp [ablob, ByteArray.size]

/-- **A Rust header encodes to at least 96 octets** before the seal: $\mathbf{H}_P$, $\mathbf{H}_R$ and
$\mathbf{H}_X$ are `[u8; 32]`, and the unsigned header contains them in full. -/
theorem header_encodeUnsigned_ge (h : jam_codec.Header) : 96 ≤ (header h).encodeUnsigned.length := by
  have := Spec.Decode.header_hashes_le_encodeUnsigned (header h)
  simp only [header, ablob_size] at this ⊢
  simp at this
  omega

/-- A block the Rust decoder accepts encodes (jam-lean's $\mathcal{E}$ of its bridge) to exactly as many
octets as the input. -/
theorem decode_block_encode_length (p : JAM.Params) (bs : Slice U8) (e c : Usize)
    (he : p.epochLen = e.val) (hc : p.coreCount = c.val) (b : jam_codec.Block)
    (hd : jam_codec.decode_block bs e c = ok (some b)) :
    (blockOf b).encode.length = bs.val.length := by
  have hs := Refines.JamCodec.decode_block_spec p bs e c he hc
  rw [hd, WP.spec_ok, Spec.Decode.run_toOption] at hs
  obtain ⟨hs, -⟩ := hs
  show (Bridge.block b).encode.length = _
  split at hs
  · rename_i y q hat
    split at hs
    · rename_i hq
      simp only [Option.map_some, Option.filter_some] at hs
      split at hs
      · simp only [Option.some.injEq] at hs
        have := Spec.Decode.encLen_block p (blob bs) 0 y q hat
        rw [hs]; rw [hq, Refines.JamCodec.blob_size] at this; omega
      · simp at hs
    · simp at hs
  · simp at hs

/-- Every block `decode_block` returns carries `BlockSorted`. -/
theorem decode_block_sorted (p : JAM.Params) (bs : Slice U8) (e c : Usize)
    (he : p.epochLen = e.val) (hc : p.coreCount = c.val) (b : jam_codec.Block)
    (hd : jam_codec.decode_block bs e c = ok (some b)) : BlockSorted b := by
  have hs := Refines.JamCodec.decode_block_spec p bs e c he hc
  rw [hd, WP.spec_ok] at hs
  exact hs.2 b rfl

/-- **The block's header in `hfit`, and `hxparts`, from decoding.** -/
theorem decode_block_hfit (p : JAM.Params) (bs : Slice U8) (e c : Usize)
    (he : p.epochLen = e.val) (hc : p.coreCount = c.val)
    (hcap : 9 * bs.val.length ≤ Usize.max) (b : jam_codec.Block)
    (hd : jam_codec.decode_block bs e c = ok (some b)) :
    (header b.header).encode.length ≤ Usize.max ∧
    ((blockOf b).extrinsic.hashParts.map List.length).sum +
      (blockOf b).extrinsic.encode.length ≤ Usize.max := by
  have hl := decode_block_encode_length p bs e c he hc b hd
  have hb := Spec.Decode.block_encode_length (blockOf b)
  have hp := Spec.Decode.hashParts_length_le (blockOf b).extrinsic
  have hbs : bs.val.length ≤ Usize.max := by scalar_tac
  simp only [blockOf] at hl hb hp ⊢
  omega

/-- **`hu` from decoding.** -/
theorem decode_block_hu (p : JAM.Params) (bs : Slice U8) (e c : Usize)
    (he : p.epochLen = e.val) (hc : p.coreCount = c.val)
    (hcap : 9 * bs.val.length ≤ Usize.max) (b : jam_codec.Block)
    (hd : jam_codec.decode_block bs e c = ok (some b)) :
    (header b.header).encodeUnsigned.length + 300 ≤ Usize.max := by
  have hl := decode_block_encode_length p bs e c he hc b hd
  have hb := Spec.Decode.block_encode_length (blockOf b)
  have hu := Spec.Decode.header_encodeUnsigned_le (header b.header)
  have h96 := header_encodeUnsigned_ge b.header
  simp only [blockOf] at hl hb
  omega

/-- **`hgfit` from decoding.** Each guaranteed report's encoding is part of the block's. -/
theorem decode_block_hgfit (p : JAM.Params) (bs : Slice U8) (e c : Usize)
    (he : p.epochLen = e.val) (hc : p.coreCount = c.val) (b : jam_codec.Block)
    (hd : jam_codec.decode_block bs e c = ok (some b)) :
    ∀ g ∈ b.extrinsic.guarantees.val, (workReport g.report).encode.length ≤ Usize.max := by
  intro g hg
  have hl := decode_block_encode_length p bs e c he hc b hd
  have hb := Spec.Decode.block_encode_length (blockOf b)
  have hr := Spec.Decode.report_encode_le (extrinsic b.extrinsic) (guarantee g)
    (by simp only [extrinsic]; exact List.mem_map_of_mem hg)
  have hbs : bs.val.length ≤ Usize.max := by scalar_tac
  simp only [blockOf, extrinsicOf_eq] at hl hb
  simp only [guarantee] at hr
  omega

/-- **Block import of a block the Rust decoder returned, every cryptographic primitive and Ψ_M proved.** For a block
`b` that `jam_codec::decode_block` returned for the input `bs`, the Rust `import_block` returns jam-lean's
`importBlockWith` (as `import_block_spec_interp`). Of `import_block_spec_interp`'s hypotheses, `hsort`,
`hxparts`, `hu`, `hgfit` and the block's own header in `hfit` are gone; in their place are the
decoder's parameters (`he`, `hc`) and the physical bound `hcap` on the input's length. Not covered: the
decoder returning `none`, and that `blockOf b` is what jam-lean's decoder reads from `bs` (that is
`Refines.JamCodec.decode_block_spec`, not composed here). -/
theorem import_block_spec_decoded {S : jam_ring.srs.Srs} {srs : JamCrypto.Ring.Srs}
    (hSrs : Refines.JamRing.SrsRepr S srs) (h : jam_hash.sha512.Sha512Impl)
    (k : jam_hash.shake.Shake) (rp : jam_work.Params) (inv : jam_accumulate.invoke.Interp)
    (chain : JAM.Chain) (ancestors : Slice jam_codec.Header)
    (hanc : chain.ancestors = ancestors.val.map header)
    (s : state.State) (bs : Slice U8) (e c : Usize) (b : jam_codec.Block)
    (he : (Work.paramsOf rp).epochLen = e.val) (hc : (Work.paramsOf rp).coreCount = c.val)
    (hd : jam_codec.decode_block bs e c = ok (some b))
    (hcap : 9 * bs.val.length ≤ Usize.max)
    (hfitA : ∀ g ∈ ancestors.val, (header g).encode.length ≤ Usize.max)
    (hs : StateInvR s) (hser : StateRoot.SerialFits s)
    (h64 : 2 ^ 32 < Usize.max)
    (hP : Refines.JamBlock.ParamsOK (Work.paramsOf rp))
    (hI : Spec.StateInv.StateInv (Work.paramsOf rp) (stateOf s))
    (hBA : Discharge.BlockAccOK (Work.paramsOf rp) (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp)))
      chain (stateOf s) (blockOf b))
    (hAC : Discharge.AcctCap (Work.paramsOf rp) (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp)))
      chain (stateOf s) (blockOf b)) :
    import.import_block jam_accumulate.invoke.Interp.Insts.Jam_accumulateInvokeInvokeMemory
        jam_pvm.memory.Memory.Insts.Jam_pvmMemMem rp S h k inv ancestors s b ⦃ p =>
      Lifts (fun st : state.State × jam_block.ImportTrace => (stateOf st.1, importTrace st.2)) p.1
        (JAM.importBlockWith (Work.paramsOf rp) (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp)))
          chain (stateOf s) (blockOf b)) ∧
      ∀ st, p.1 = .Ok st → StateInvR st.1 ∧ ∀ r ∈ st.2.available.val, Bridge.ReportSorted r ⦄ := by
  have hf := decode_block_hfit _ bs e c he hc hcap b hd
  have hfit : ∀ g ∈ ancestors.val ++ [b.header], (header g).encode.length ≤ Usize.max := by
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact hfitA g hg
    · rw [List.mem_singleton] at hg; subst hg; exact hf.1
  exact import_block_spec_interp hSrs h k rp inv chain ancestors hanc s b hfit
    (decode_block_sorted _ bs e c he hc b hd) hs hser hf.2 (decode_block_hu _ bs e c he hc hcap b hd)
    h64 hP (decode_block_hgfit _ bs e c he hc b hd) hI hBA hAC

section witness

open Refines.JamBlock.Witness

/-! The witness block is `b1`: `Witness.b0` (empty extrinsic, slot 1, zero signatures) with zero H_R and
H_X. The kernel evaluates jam-lean's decoder on its octets; it could not do so for `b0`, whose H_R is
σ's state root (a Blake2b hash the kernel would recompute). Like `b0`, `b1` is rejected by jam-lean (its
H_R is wrong, its seal is not a signature), so only the reject path is instantiated. -/

/-- The witness block: no extrinsic, zero hashes and signatures. -/
def b1 : jam_codec.Block :=
  ⟨{ h0 with prior_state_root := zeros 32#usize, extrinsic_hash := zeros 32#usize }, x0⟩

theorem b1_sorted : BlockSorted b1 := by simp [BlockSorted, b1, x0]

theorem b1_assurances : (blockOf b1).extrinsic.assurances = [] := by
  simp [blockOf, b1, x0, extrinsicOf]

section
open Spec.BlockImport Spec.StateInv Refines.JamBlock.Discharge

theorem witness1_hBA (c : JAM.Crypto) (chain : JAM.Chain) :
    BlockAccOK JAM.Params.tiny c chain (stateOf s0) (blockOf b1) := by
  intro p hp
  rw [Spec.BlockWitness.throughGuarantees_avail_nil b1_assurances hp]
  refine blockAcc_empty _ _ _ s0_ready s0_alwaysAcc s0_accounts ?_
  simp only [Spec.Acc.accPrep, accPreOf, JAM.State.partialState, s0_alwaysAcc]
  simp
  decide

theorem witness1_hAC (c : JAM.Crypto) (chain : JAM.Chain) :
    AcctCap JAM.Params.tiny c chain (stateOf s0) (blockOf b1) := by
  intro p hp
  rw [Spec.BlockWitness.throughGuarantees_avail_nil b1_assurances hp]
  refine acctCap_empty _ _ _ s0_ready s0_alwaysAcc ?_
  intro k a h
  simp only [accPreOf, JAM.State.partialState, s0_accounts] at h
  simp at h

end

def benc0 : List U8 := (Bridge.block b1).encode.map (fun x => (⟨BitVec.ofNat 8 x.toNat⟩ : U8))

theorem benc0_length : benc0.length < 1000 := by decide +kernel

/-- The witness block `b1`'s octets: jam-lean's $\mathcal{E}$ of its bridge. -/
def bs0 : Slice U8 :=
  Slice.from benc0 (by have := StateRoot.usize_max_ge'; have := benc0_length; omega)

/-- `y` is `b1`'s bridge, field by field: a check the kernel can evaluate (jam-lean's block types have no
`DecidableEq`; every field of `b1` is octets, a number or empty). -/
def isB1 (y : JAM.Block) : Bool :=
  let H := (Bridge.block b1).header
  decide (y.header.parent = H.parent) && decide (y.header.priorStateRoot = H.priorStateRoot) &&
  decide (y.header.extrinsicHash = H.extrinsicHash) && decide (y.header.slot = H.slot) &&
  y.header.epochMark.isNone && y.header.winnersMark.isNone && y.header.offendersMark.isEmpty &&
  decide (y.header.authorIndex = H.authorIndex) && decide (y.header.vrfSig = H.vrfSig) &&
  decide (y.header.sealSig = H.sealSig) && y.extrinsic.tickets.isEmpty &&
  y.extrinsic.disputes.verdicts.isEmpty && y.extrinsic.disputes.culprits.isEmpty &&
  y.extrinsic.disputes.faults.isEmpty && y.extrinsic.preimages.isEmpty &&
  y.extrinsic.assurances.isEmpty && y.extrinsic.guarantees.isEmpty

theorem eq_of_isB1 (y : JAM.Block) (h : isB1 y = true) : y = Bridge.block b1 := by
  obtain ⟨⟨p, r, x, sl, em, wm, om, a, v, sg⟩, ⟨t, ⟨dv, dc, df⟩, pr, au, gs⟩⟩ := y
  simp only [isB1, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none,
    List.isEmpty_iff, and_assoc] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- jam-lean's decoder reads `b1` back from `bs0` (evaluated by the kernel). -/
theorem witness_run :
    JAM.Decoder.run (JAM.Block.decode JAM.Params.tiny) (blob bs0) = .ok (Bridge.block b1) := by
  have h : (match JAM.Decoder.run (JAM.Block.decode JAM.Params.tiny) (blob bs0) with
      | .ok y => isB1 y | .error _ => false) = true := by decide +kernel
  generalize JAM.Decoder.run (JAM.Block.decode JAM.Params.tiny) (blob bs0) = r at h ⊢
  cases r with
  | ok y => rw [eq_of_isB1 y h]
  | error _ => exact absurd h (by simp)

/-- **The Rust decoder returns `b1` for `bs0`** (tiny parameters: E = 12, C = 2). -/
theorem witness_decode : jam_codec.decode_block bs0 12#usize 2#usize = ok (some b1) := by
  have h := Refines.JamCodec.decode_block_tiny bs0
  rw [witness_run] at h
  generalize jam_codec.decode_block bs0 12#usize 2#usize = r at h ⊢
  cases r with
  | ret r =>
    rw [WP.spec_ok] at h
    obtain ⟨h1, h2⟩ := h
    have hc : decide (Spec.Decode.CoresFit (Bridge.block b1).extrinsic) = true := by decide +kernel
    simp only [Except.toOption, Option.filter_some, hc, ite_true] at h1
    cases r with
    | none => simp at h1
    | some b =>
      simp only [Option.map_some, Option.some.injEq] at h1
      have := block_injective_of_sorted (h2 b rfl) (b1_sorted) h1
      rw [this]
  | vis i k => rw [WP.spec_vis] at h; exact h.elim
  | div => rw [WP.spec_div] at h; exact h.elim

/-- **`import_block_spec_decoded`'s hypotheses are jointly satisfiable**, except the 64-bit target
`h64`: at the witness state `s0`, the octets `bs0` (which decode to `b1`), tiny parameters, the empty SRS
and no ancestors. As for `Wrapper.import_block_spec_witness`, under the real crypto jam-lean rejects
`b1`, so only the reject path is instantiated. -/
theorem witness_decoded (h64 : 2 ^ 32 < Usize.max) :
    import.import_block jam_accumulate.invoke.Interp.Insts.Jam_accumulateInvokeInvokeMemory
        jam_pvm.memory.Memory.Insts.Jam_pvmMemMem rpTiny ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩
        ⟨⟩ ⟨⟩ () anc0 s0 b1 ⦃ p =>
      Lifts (fun st : state.State × jam_block.ImportTrace => (stateOf st.1, importTrace st.2)) p.1
        (JAM.importBlockWith JAM.Params.tiny (JAM.cryptoFor ⟨#[], #[], []⟩ (JAM.ringDomainOf JAM.Params.tiny))
          chain0 (stateOf s0) (blockOf b1)) ∧
      ∀ st, p.1 = .Ok st → StateInvR st.1 ∧ ∀ r ∈ st.2.available.val, Bridge.ReportSorted r ⦄ := by
  have hP : Refines.JamBlock.ParamsOK (Work.paramsOf rpTiny) := by
    rw [paramsOf_rpTiny]; exact Refines.JamBlock.paramsOK_tiny
  have hI : Spec.StateInv.StateInv (Work.paramsOf rpTiny) (stateOf s0) := by
    rw [paramsOf_rpTiny]; exact witness_hI
  have hcap : 9 * bs0.val.length ≤ Usize.max := by
    have := StateRoot.usize_max_ge'
    have := StateRoot.usize_max_ge'
    have := benc0_length
    simp only [bs0, Slice.from_val]
    omega
  have := import_block_spec_decoded Refines.JamRing.srsRepr_empty ⟨⟩ ⟨⟩ rpTiny () chain0 anc0
    witness_hanc s0 bs0 12#usize 2#usize b1 (by rw [paramsOf_rpTiny]; rfl) (by rw [paramsOf_rpTiny]; rfl)
    witness_decode hcap (by simp [anc0]) witness_hs witness_hser h64 hP hI
    (by rw [paramsOf_rpTiny]; exact witness1_hBA _ chain0)
    (by rw [paramsOf_rpTiny]; exact witness1_hAC _ chain0)
  rwa [paramsOf_rpTiny] at this

end witness

end Refines.JamBlock.Decoded
