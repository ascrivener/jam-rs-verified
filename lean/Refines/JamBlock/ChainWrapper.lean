import Refines.JamBlock.Chain
import Refines.JamBlock.Wrapper

/-! # Block import along a chain, through the `import_block` wrapper

`importChain` calls the Rust wrapper `jam_block::import::import_block` block by block (`runChain`):
the wrapper fixes the proved crypto and computes the prior state root (`state_root`), the extrinsic hash
(`extrinsic_hash`) and the ring domain (`domain_size`) itself, so the chain theorem has no caller-supplied
root or hash. `import_chain_spec_interp` is the headline: Ψ_M the proved PVM interpreter.

What carries from one block to the next: `StateInvR` and jam-lean's `StateInv` (`0 < E`). Per block on
the block alone (`WBlockOK`): `hsort`, `hu`, `hall`, `hxparts`; `hfit` over every header. Per block at
jam-lean's intermediate state σ (`WStepOK`): `hBA`, `hAC`, `hcap` (`DisputesCapJ`) and `hser`
(`SerialFits` of the Rust state bridging to σ). Ancestors are never truncated
(`Spec.BlockImport.importChainWith`). -/

open Aeneas Aeneas.Std Result jam_block Bridge Bridge.Block Spec.BlockImportClosed Refines.JamBlock.Chain

namespace Refines.JamBlock.ChainWrapper

/-- The Rust wrapper `import_block` over a list of blocks (`runChain`): each block on the previous
    block's posterior state, with the headers retained so far, `inv` threaded, stopping at the first
    `Err`. -/
def importChain {I M : Type} (invI : jam_accumulate.invoke.Invoke I M) (memI : jam_pvm.mem.Mem M)
    (rp : jam_work.Params) (S : jam_ring.srs.Srs) (h : jam_hash.sha512.Sha512Impl)
    (k : jam_hash.shake.Shake) :
    I → List jam_codec.Header → state.State → List jam_codec.Block →
    Result (core.result.Result (state.State × List jam_block.ImportTrace) import.BlockError × I) :=
  runChain (fun inv anc s b => import.import_block invI memI rp S h k inv anc s b) id

/-- The per-block hypotheses that depend on the block only, in order: `hsort` (`BlockSorted`), `hu` (the
    unsigned header's encoding fits), `hall` (`GuaranteeOk` for every guarantee) and `hxparts` (the
    extrinsic hash's parts and the extrinsic's encoding fit). -/
def WBlockOK (b : jam_codec.Block) : Prop :=
  BlockSorted b ∧ (header b.header).encodeUnsigned.length + 300 ≤ Usize.max ∧
    (∀ g ∈ b.extrinsic.guarantees.val, Refines.JamReports.GuaranteeOk g) ∧
    ((blockOf b).extrinsic.hashParts.map List.length).sum + (blockOf b).extrinsic.encode.length ≤ Usize.max

/-- The per-block hypotheses at jam-lean's intermediate state `σ` with retained headers `ch`, in order:
    `hBA` (`Discharge.BlockAccOK`), `hAC` (`Discharge.AcctCap`, the trusted row (A′)), `hcap`
    (`DisputesCapJ`, room in ψ; physical capacity) and `hser` (`StateRoot.SerialFits` of every Rust state
    with `StateInvR` bridging to σ, which is unique by `stateOf_injective`; physical capacity). -/
def WStepOK (P : JAM.Params) (c : JAM.Crypto) (ch : JAM.Chain) (σ : JAM.State) (b : jam_codec.Block) : Prop :=
  Discharge.BlockAccOK P c ch σ (blockOf b) ∧ Discharge.AcctCap P c ch σ (blockOf b) ∧
    DisputesCapJ σ.disputes ∧ (∀ s', StateInvR s' → stateOf s' = σ → StateRoot.SerialFits s')

/-- The chain-level hypotheses at every block (`ChainOKG`): for each split `blocks = pre ++ b :: post`
    such that jam-lean accepts `pre`, `WStepOK` (`hBA`, `hAC`, `hcap`, `hser`) at the state and retained
    headers `pre` leads to. -/
def WChainOK (P : JAM.Params) (c : JAM.Crypto) (chain : JAM.Chain) (σ : JAM.State)
    (blocks : List jam_codec.Block) : Prop :=
  ChainOKG P c id (WStepOK P c) chain σ blocks

/-- **Block import along a chain through the wrapper** (Ψ_M a parameter): the Rust `import_block` run
    over `blocks` returns jam-lean's `importChainWith P (cryptoFor srs (ringDomainOf P))` through
    `Lifts`. Hypotheses: `hSrs`, the Ψ_M refinements (`hinv`, `hok`), `h64`, `ParamsOK`, `0 < E`;
    `hanc`, `StateInvR` and `StateInv` of the starting state; `hlen`, `hfit` over every header,
    `WBlockOK` at every block and `WChainOK` (at every block, at jam-lean's intermediate state). -/
theorem import_chain_spec_pvm {I M : Type} (invI : jam_accumulate.invoke.Invoke I M)
    (memI : jam_pvm.mem.Mem M) {S : jam_ring.srs.Srs} {srs : JamCrypto.Ring.Srs}
    (hSrs : Refines.JamRing.SrsRepr S srs) (h : jam_hash.sha512.Sha512Impl)
    (k : jam_hash.shake.Shake) (rp : jam_work.Params)
    (Rm : M → PVM.Memory → Prop)
    (hinv : Refines.JamAccumulate.InvokeRefinesInv invI Rm) (hok : Bridge.Pvm.MemOK memI Rm)
    (h64 : 2 ^ 32 < Usize.max)
    (hP : Refines.JamBlock.ParamsOK (Work.paramsOf rp)) (hE : 0 < (Work.paramsOf rp).epochLen)
    (blocks : List jam_codec.Block) (inv : I) (chain : JAM.Chain)
    (anc : List jam_codec.Header) (s : state.State)
    (hanc : chain.ancestors = anc.map header) (hs : StateInvR s)
    (hI : Spec.StateInv.StateInv (Work.paramsOf rp) (stateOf s))
    (hlen : anc.length + blocks.length ≤ Usize.max)
    (hfit : ∀ g ∈ anc ++ blocks.map (·.header), (header g).encode.length ≤ Usize.max)
    (hblk : ∀ b ∈ blocks, WBlockOK b)
    (hC : WChainOK (Work.paramsOf rp) (JAM.cryptoFor srs (ringDomainOf (Work.paramsOf rp))) chain
      (stateOf s) blocks) :
    importChain invI memI rp S h k inv anc s blocks ⦃ p =>
      Lifts (fun st : state.State × List jam_block.ImportTrace => (stateOf st.1, st.2.map importTrace)) p.1
        (Spec.BlockImport.importChainWith (Work.paramsOf rp)
          (JAM.cryptoFor srs (ringDomainOf (Work.paramsOf rp))) chain (stateOf s) (blocks.map blockOf)) ⦄ :=
  runChain_spec _ id (Work.paramsOf rp) _ WBlockOK (WStepOK _ _)
    (fun inv chain anc s b hanc hfit hs hI hQ hPre => by
      obtain ⟨hsort, hu, hall, hxparts⟩ := hQ
      obtain ⟨hBA, hAC, hcap, hser⟩ := hPre
      exact Wrapper.import_block_spec_pvm invI memI hSrs h k rp inv chain anc hanc s b hfit hsort hs
        (hser s hs rfl) hxparts hu Rm hinv hok h64 hP (fun g hg => (hall g hg).2) hI hBA hAC)
    (fun _ _ _ h => ⟨h.1, h.2.1⟩) hE blocks inv chain anc s hanc hs hI hlen hfit hblk hC

/-- **Block import along a chain, the headline**: `import_chain_spec_pvm` with Ψ_M the proved PVM
    interpreter on the page memory. The Rust wrapper `import_block`, called block by block, returns
    jam-lean's `importChainWith P (cryptoFor srs (ringDomainOf P))` through `Lifts`. -/
theorem import_chain_spec_interp {S : jam_ring.srs.Srs} {srs : JamCrypto.Ring.Srs}
    (hSrs : Refines.JamRing.SrsRepr S srs) (h : jam_hash.sha512.Sha512Impl)
    (k : jam_hash.shake.Shake) (rp : jam_work.Params) (h64 : 2 ^ 32 < Usize.max)
    (hP : Refines.JamBlock.ParamsOK (Work.paramsOf rp)) (hE : 0 < (Work.paramsOf rp).epochLen)
    (blocks : List jam_codec.Block) (inv : jam_accumulate.invoke.Interp)
    (chain : JAM.Chain) (anc : List jam_codec.Header) (s : state.State)
    (hanc : chain.ancestors = anc.map header) (hs : StateInvR s)
    (hI : Spec.StateInv.StateInv (Work.paramsOf rp) (stateOf s))
    (hlen : anc.length + blocks.length ≤ Usize.max)
    (hfit : ∀ g ∈ anc ++ blocks.map (·.header), (header g).encode.length ≤ Usize.max)
    (hblk : ∀ b ∈ blocks, WBlockOK b)
    (hC : WChainOK (Work.paramsOf rp) (JAM.cryptoFor srs (ringDomainOf (Work.paramsOf rp))) chain
      (stateOf s) blocks) :
    importChain jam_accumulate.invoke.Interp.Insts.Jam_accumulateInvokeInvokeMemory
        jam_pvm.memory.Memory.Insts.Jam_pvmMemMem rp S h k inv anc s blocks ⦃ p =>
      Lifts (fun st : state.State × List jam_block.ImportTrace => (stateOf st.1, st.2.map importTrace)) p.1
        (Spec.BlockImport.importChainWith (Work.paramsOf rp)
          (JAM.cryptoFor srs (ringDomainOf (Work.paramsOf rp))) chain (stateOf s) (blocks.map blockOf)) ⦄ :=
  import_chain_spec_pvm _ _ hSrs h k rp Bridge.Pvm.memRel (Refines.JamAccumulate.invokeRefinesInv_interp h64)
    Refines.JamPvm.memory_memOK h64 hP hE blocks inv chain anc s hanc hs hI hlen hfit hblk hC

end Refines.JamBlock.ChainWrapper

namespace Refines.JamBlock.Witness

open Refines.JamBlock.ChainWrapper

/-- The wrapper chain's hypotheses at the one-block witness: only the split `[] ++ [b0]` exists, at σ0. -/
theorem witness_wchainOK (c : JAM.Crypto) :
    WChainOK JAM.Params.tiny c chain0 (stateOf s0) [b0] := by
  intro pre b post σ ts hb hr
  match pre, hb with
  | [], hb =>
    simp only [List.nil_append, List.cons.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    simp only [List.map_nil, Spec.BlockImport.importChainWith_nil, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, -⟩ := hr
    refine ⟨by simpa using witness_hBA c chain0, by simpa using witness_hAC c chain0, ?_, ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := witness_hs.disputes
      have hc := witness_hcap
      simp only [Bridge.StateCap] at hc
      simp only [DisputesCapJ, stateOf, disputesState,
        Bridge.JamCollections.sortedSet_size _ _ h1, Bridge.JamCollections.sortedSet_size _ _ h2,
        Bridge.JamCollections.sortedSet_size _ _ h3, Bridge.JamCollections.sortedSet_size _ _ h4]
      exact hc
    · intro s' hs' he
      rw [Bridge.Block.stateOf_injective hs' witness_hs he]
      exact Wrapper.witness_hser
  | _ :: pre', hb =>
    have := congrArg List.length hb
    simp at this

/-- **The wrapper chain's hypotheses are satisfiable**: `import_chain_spec_interp` at the one-block chain
    `[b0]` from s0, with the empty SRS. A one-block witness exercises every hypothesis but not the
    carry-forward between two blocks. -/
theorem import_chain_wrapper_witness (h64 : 2 ^ 32 < Usize.max) :
    importChain jam_accumulate.invoke.Interp.Insts.Jam_accumulateInvokeInvokeMemory
        jam_pvm.memory.Memory.Insts.Jam_pvmMemMem rpTiny ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩
        ⟨⟩ ⟨⟩ () anc0.val s0 [b0] ⦃ p =>
      Lifts (fun st : state.State × List jam_block.ImportTrace => (stateOf st.1, st.2.map importTrace)) p.1
        (Spec.BlockImport.importChainWith JAM.Params.tiny
          (JAM.cryptoFor ⟨#[], #[], []⟩ (ringDomainOf JAM.Params.tiny)) chain0 (stateOf s0) [blockOf b0]) ⦄ := by
  have hP : Refines.JamBlock.ParamsOK (Work.paramsOf rpTiny) := by
    rw [paramsOf_rpTiny]; exact Refines.JamBlock.paramsOK_tiny
  have hI : Spec.StateInv.StateInv (Work.paramsOf rpTiny) (stateOf s0) := by
    rw [paramsOf_rpTiny]; exact witness_hI
  have hC : WChainOK (Work.paramsOf rpTiny) (JAM.cryptoFor ⟨#[], #[], []⟩ (ringDomainOf (Work.paramsOf rpTiny)))
      chain0 (stateOf s0) [b0] := by
    rw [paramsOf_rpTiny]; exact witness_wchainOK _
  have := import_chain_spec_interp Refines.JamRing.srsRepr_empty ⟨⟩ ⟨⟩ rpTiny h64 hP
    (by rw [paramsOf_rpTiny]; decide) [b0] () chain0 anc0.val s0 witness_hanc witness_hs hI
    (by simp only [anc0, Slice.new_val, List.length_nil, List.length_singleton]; scalar_tac)
    (fun g hg => witness_hfit g (by simpa using hg))
    (fun b hb => by
      simp only [List.mem_singleton] at hb; subst hb
      exact ⟨witness_hsort, witness_hu, witness_hall, Wrapper.witness_hxparts⟩)
    hC
  rwa [paramsOf_rpTiny] at this

end Refines.JamBlock.Witness
