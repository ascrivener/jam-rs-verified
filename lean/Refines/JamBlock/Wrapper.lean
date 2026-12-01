import Refines.JamBlock.Closed
import Refines.JamBlock.StateRoot
import Refines.JamBlock.Encode
import Refines.JamBlock.Witness

/-! # The block-import wrapper `import_block`

`jam_block::import::import_block` is `import_block_with` with every cryptographic primitive the proved
one (as in `Refines.JamBlock.Closed`), and it computes the two inputs `import_block_with` takes as
arguments: the prior state root $\mathcal{M}_\sigma(\sigma)$ (`state_root` over the proved Blake2b) and
$\mathbf{H}_X$'s value (`extrinsic_hash` over the proved Blake2b), plus the ring domain
`domain_size(3C)`. So the theorems here drop `Closed`'s `root`/`hroot`, `xh`/`hxh` and `dom`/`hd`:

* `hroot` by `StateRoot.state_root_blake2b`, under `StateInvR s` and `SerialFits s`;
* `hxh` by `Encode.extrinsic_hash_spec`, under `BlockSorted b` and `hxparts` (which implies `hxfit`);
* `hd` by `Closed.ring_domain_spec`, under `ParamsOK`.

`import_block_spec_interp` is the headline: Ψ_M the proved PVM interpreter, every primitive proved. -/

open Aeneas Aeneas.Std Result jam_block Bridge Bridge.Block Spec.BlockImportClosed

namespace Refines.JamBlock.Wrapper

open Refines.JamBlock.Closed

/-- The block bridge's extrinsic is jam-codec's extrinsic bridge (the same fields). -/
theorem extrinsicOf_eq (x : jam_codec.Extrinsic) : extrinsicOf x = extrinsic x := rfl

/-- **Block import, the wrapper, every cryptographic primitive proved** (Ψ_M a parameter). The Rust
    `import_block` over the parsed SRS `S` returns jam-lean's `importBlockWith P (cryptoFor srs
    (JAM.ringDomainOf P))`, and on success its post-state keeps `StateInvR`. Compared with
    `Closed.import_block_spec_pvm_inv`, the state root, the extrinsic hash and the ring domain are
    computed by the Rust, so `hroot`, `hxh` and `hd` are gone; `hser` (`state_root`'s capacity bound)
    and `hxparts` (`extrinsic_hash`'s, which implies `hxfit`) take their place. `StateCap` is derived
    (`Discharge.stateCap_of_inv`), and of `GuaranteeOk` only the size part `hgfit` is assumed: its
    `ReportSorted` part is `hsort`. -/
theorem import_block_spec_pvm_tr {I M : Type} (invI : jam_accumulate.invoke.Invoke I M)
    (memI : jam_pvm.mem.Mem M) {S : jam_ring.srs.Srs} {srs : JamCrypto.Ring.Srs}
    (hSrs : Refines.JamRing.SrsRepr S srs) (h : jam_hash.sha512.Sha512Impl)
    (k : jam_hash.shake.Shake) (rp : jam_work.Params) (inv : I)
    (chain : JAM.Chain) (ancestors : Slice jam_codec.Header)
    (hanc : chain.ancestors = ancestors.val.map header)
    (s : state.State) (b : jam_codec.Block)
    (hfit : ∀ g ∈ ancestors.val ++ [b.header], (header g).encode.length ≤ Usize.max)
    (hsort : BlockSorted b) (hs : StateInvR s)
    (hser : StateRoot.SerialFits s)
    (hxparts : ((blockOf b).extrinsic.hashParts.map List.length).sum +
      (blockOf b).extrinsic.encode.length ≤ Usize.max)
    (hu : (header b.header).encodeUnsigned.length + 300 ≤ Usize.max)
    (Rm : M → PVM.Memory → Prop)
    (hinv : Refines.JamAccumulate.InvokeRefinesInv invI Rm) (hok : Bridge.Pvm.MemOK memI Rm)
    (h64 : 2 ^ 32 < Usize.max)
    (hP : Refines.JamBlock.ParamsOK (Work.paramsOf rp))
    (hgfit : ∀ g ∈ b.extrinsic.guarantees.val, (Bridge.workReport g.report).encode.length ≤ Usize.max)
    (hI : Spec.StateInv.StateInv (Work.paramsOf rp) (stateOf s))
    (hBA : Discharge.BlockAccOK (Work.paramsOf rp) (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp)))
      chain (stateOf s) (blockOf b))
    (hAC : Discharge.AcctCap (Work.paramsOf rp) (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp)))
      chain (stateOf s) (blockOf b)) :
    import.import_block invI memI rp S h k inv ancestors s b ⦃ p =>
      Lifts (fun st : state.State × jam_block.ImportTrace => (stateOf st.1, importTrace st.2)) p.1
        (JAM.importBlockWith (Work.paramsOf rp) (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp)))
          chain (stateOf s) (blockOf b)) ∧
      ∀ st, p.1 = .Ok st → StateInvR st.1 ∧ ∀ r ∈ st.2.available.val, ReportSorted r ⦄ := by
  have hxs : ExtrinsicSorted b.extrinsic := hsort
  have hxp : ((extrinsic b.extrinsic).hashParts.map List.length).sum +
      (extrinsic b.extrinsic).encode.length ≤ Usize.max := hxparts
  have hxfit : (blockOf b).extrinsic.encode.length ≤ Usize.max := by
    simp only [blockOf, extrinsicOf_eq]; omega
  have hC := hP.coreBound
  simp only [Work.paramsOf] at hC
  unfold import.import_block
  step with StateRoot.state_root_blake2b s hs hser as ⟨root, hroot⟩
  step with Refines.JamBlock.extrinsic_hash_spec jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256 Refines.JamHash.Blake2b.blake2b_hashRefines b.extrinsic hxs hxp
    as ⟨xh, hxh⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step with ring_domain_spec rp hP i1 (by simp_all) as ⟨dom, hd⟩
  exact import_block_spec_pvm_inv_tr invI memI hSrs dom h k rp inv hd chain ancestors hanc root xh s b hfit
    (by rw [hashList_eq_octets32]; exact hroot) (by rw [hashList_eq_octets32]; exact hxh) hsort hs hu
    Rm hinv hok h64 hP (fun g hg => ⟨hsort g hg, hgfit g hg⟩) hI hBA hAC hxfit

/-- `import_block_spec_pvm_tr` without the trace conjunct (the original statement). -/
theorem import_block_spec_pvm {I M : Type} (invI : jam_accumulate.invoke.Invoke I M)
    (memI : jam_pvm.mem.Mem M) {S : jam_ring.srs.Srs} {srs : JamCrypto.Ring.Srs}
    (hSrs : Refines.JamRing.SrsRepr S srs) (h : jam_hash.sha512.Sha512Impl)
    (k : jam_hash.shake.Shake) (rp : jam_work.Params) (inv : I)
    (chain : JAM.Chain) (ancestors : Slice jam_codec.Header)
    (hanc : chain.ancestors = ancestors.val.map header)
    (s : state.State) (b : jam_codec.Block)
    (hfit : ∀ g ∈ ancestors.val ++ [b.header], (header g).encode.length ≤ Usize.max)
    (hsort : BlockSorted b) (hs : StateInvR s)
    (hser : StateRoot.SerialFits s)
    (hxparts : ((blockOf b).extrinsic.hashParts.map List.length).sum +
      (blockOf b).extrinsic.encode.length ≤ Usize.max)
    (hu : (header b.header).encodeUnsigned.length + 300 ≤ Usize.max)
    (Rm : M → PVM.Memory → Prop)
    (hinv : Refines.JamAccumulate.InvokeRefinesInv invI Rm) (hok : Bridge.Pvm.MemOK memI Rm)
    (h64 : 2 ^ 32 < Usize.max)
    (hP : Refines.JamBlock.ParamsOK (Work.paramsOf rp))
    (hgfit : ∀ g ∈ b.extrinsic.guarantees.val, (Bridge.workReport g.report).encode.length ≤ Usize.max)
    (hI : Spec.StateInv.StateInv (Work.paramsOf rp) (stateOf s))
    (hBA : Discharge.BlockAccOK (Work.paramsOf rp) (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp)))
      chain (stateOf s) (blockOf b))
    (hAC : Discharge.AcctCap (Work.paramsOf rp) (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp)))
      chain (stateOf s) (blockOf b)) :
    import.import_block invI memI rp S h k inv ancestors s b ⦃ p =>
      Lifts (fun st : state.State × jam_block.ImportTrace => (stateOf st.1, importTrace st.2)) p.1
        (JAM.importBlockWith (Work.paramsOf rp) (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp)))
          chain (stateOf s) (blockOf b)) ∧
      ∀ st, p.1 = .Ok st → StateInvR st.1 ⦄ :=
  WP.spec_mono (import_block_spec_pvm_tr invI memI hSrs h k rp inv chain ancestors hanc s b hfit hsort hs hser hxparts hu Rm hinv hok h64 hP hgfit hI hBA hAC) (fun _ h => ⟨h.1, fun st hst => (h.2 st hst).1⟩)

end Refines.JamBlock.Wrapper

namespace Refines.JamBlock.Wrapper

open Refines.JamBlock.Closed

/-- **Block import, the wrapper, fully closed (headline).** As `import_block_spec_pvm`, with Ψ_M the
    proved PVM interpreter (`jam-pvm`) on the page memory (`invokeRefinesInv_interp`, `memory_memOK`).
    Every cryptographic primitive, Ψ_M, the state root, the extrinsic hash and the ring domain are the
    Rust's own, proved; the hypotheses left are the state, block, parameter and capacity ones (README
    preconditions). On success it also exports the invariants the bridges are injective under:
    `StateInvR` of the post-state and `ReportSorted` of every report in the trace (so jam-lean's result
    determines the Rust result, `TraceSorted.import_block_lift_injective`). -/
theorem import_block_spec_interp {S : jam_ring.srs.Srs} {srs : JamCrypto.Ring.Srs}
    (hSrs : Refines.JamRing.SrsRepr S srs) (h : jam_hash.sha512.Sha512Impl)
    (k : jam_hash.shake.Shake) (rp : jam_work.Params) (inv : jam_accumulate.invoke.Interp)
    (chain : JAM.Chain) (ancestors : Slice jam_codec.Header)
    (hanc : chain.ancestors = ancestors.val.map header)
    (s : state.State) (b : jam_codec.Block)
    (hfit : ∀ g ∈ ancestors.val ++ [b.header], (header g).encode.length ≤ Usize.max)
    (hsort : BlockSorted b) (hs : StateInvR s)
    (hser : StateRoot.SerialFits s)
    (hxparts : ((blockOf b).extrinsic.hashParts.map List.length).sum +
      (blockOf b).extrinsic.encode.length ≤ Usize.max)
    (hu : (header b.header).encodeUnsigned.length + 300 ≤ Usize.max)
    (h64 : 2 ^ 32 < Usize.max)
    (hP : Refines.JamBlock.ParamsOK (Work.paramsOf rp))
    (hgfit : ∀ g ∈ b.extrinsic.guarantees.val, (Bridge.workReport g.report).encode.length ≤ Usize.max)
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
      ∀ st, p.1 = .Ok st → StateInvR st.1 ∧ ∀ r ∈ st.2.available.val, Bridge.ReportSorted r ⦄ :=
  import_block_spec_pvm_tr _ _ hSrs h k rp inv chain ancestors hanc s b hfit hsort hs hser hxparts hu
    Bridge.Pvm.memRel (Refines.JamAccumulate.invokeRefinesInv_interp h64) Refines.JamPvm.memory_memOK h64
    hP hgfit hI hBA hAC

/-! ## The witness -/

open Refines.JamBlock.Witness

theorem witness_hser : StateRoot.SerialFits s0 :=
  StateRoot.serialFits_of_lt s0 (by decide +kernel)

theorem witness_hxparts : ((blockOf b0).extrinsic.hashParts.map List.length).sum +
    (blockOf b0).extrinsic.encode.length ≤ Usize.max := by
  have := StateRoot.usize_max_ge'
  have : ((blockOf b0).extrinsic.hashParts.map List.length).sum +
    (blockOf b0).extrinsic.encode.length < 2 ^ 32 - 1 := by decide +kernel
  omega

/-- **The wrapper's hypotheses are jointly satisfiable**: every hypothesis of `import_block_spec_interp`
    except the 64-bit target `h64` is discharged, at the witness state `s0`, block `b0` and tiny
    parameters (`Refines.JamBlock.Witness`), with the empty SRS (`srsRepr_empty`). (Under the real
    crypto jam-lean rejects `b0`, whose seal is not a real signature; the accepting run under a model
    crypto is `Witness.import_block_with_spec_witness_accepting`.) -/
theorem import_block_spec_witness (h64 : 2 ^ 32 < Usize.max) :
    import.import_block jam_accumulate.invoke.Interp.Insts.Jam_accumulateInvokeInvokeMemory
        jam_pvm.memory.Memory.Insts.Jam_pvmMemMem rpTiny ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩
        ⟨⟩ ⟨⟩ () anc0 s0 b0 ⦃ p =>
      Lifts (fun st : state.State × jam_block.ImportTrace => (stateOf st.1, importTrace st.2)) p.1
        (JAM.importBlockWith JAM.Params.tiny (JAM.cryptoFor ⟨#[], #[], []⟩ (JAM.ringDomainOf JAM.Params.tiny))
          chain0 (stateOf s0) (blockOf b0)) ∧
      ∀ st, p.1 = .Ok st → StateInvR st.1 ∧ ∀ r ∈ st.2.available.val, Bridge.ReportSorted r ⦄ := by
  have hP : Refines.JamBlock.ParamsOK (Work.paramsOf rpTiny) := by
    rw [paramsOf_rpTiny]; exact Refines.JamBlock.paramsOK_tiny
  have hI : Spec.StateInv.StateInv (Work.paramsOf rpTiny) (stateOf s0) := by
    rw [paramsOf_rpTiny]; exact witness_hI
  have := import_block_spec_interp Refines.JamRing.srsRepr_empty ⟨⟩ ⟨⟩ rpTiny () chain0 anc0 witness_hanc
    s0 b0 witness_hfit witness_hsort witness_hs witness_hser witness_hxparts witness_hu h64 hP
    (fun g hg => (witness_hall g hg).2) hI (by rw [paramsOf_rpTiny]; exact witness_hBA _ chain0)
    (by rw [paramsOf_rpTiny]; exact witness_hAC _ chain0)
  rwa [paramsOf_rpTiny] at this

end Refines.JamBlock.Wrapper
