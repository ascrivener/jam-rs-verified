import RecompArm64.Runtime
import RecompArm64.ModelCall
import Refines.JamBlock.Closed
import Refines.JamBlock.Chain
import Refines.JamBlock.ChainWrapper

/-! # Block import, fully closed, with Ψ_M on the ARM64 native recompiler

`Refines.JamBlock.Closed.import_block_spec_pvm` keeps Ψ_M a parameter (`Invoke`/`Mem` with
`InvokeRefinesInv` and `MemOK`). Here it is the native recompiler `jam_recomp_rt::invoke::Recomp`
over a runtime `rtI` on the native memory `NativeMem`: `InvokeRefinesInv` is
`invokeRefinesInv_recomp_arm64 rtI hrt h64` and `MemOK` is `native_memOK`.

`import_block_spec` has exactly the hypotheses of `Closed.import_block_spec_interp` plus `hrt`, the
trusted runtime contract `NativeRuntime′` (H6). Beyond the trusted base of the interpreter version,
it trusts the LNSym AArch64 model (the recompiled code's semantics) through
`invokeRefinesInv_recomp_arm64`. `import_block_spec_model` discharges `hrt` with the model runtime
(`Recomp.Arm64.Model.modelRuntime_ok`), so `hrt` is satisfiable. -/

namespace Recomp.Arm64

open Aeneas Aeneas.Std Result jam_block Bridge Bridge.Block Spec.BlockImportClosed

/-- **Block import, fully closed, Ψ_M on the ARM64 native recompiler.** As
    `Refines.JamBlock.Closed.import_block_spec_interp`, with Ψ_M the recompiler over a runtime `rtI`
    meeting `NativeRuntime′` (H6, trusted) on the native memory. Also trusts the LNSym AArch64 model. -/
theorem import_block_spec {R : Type} (rtI : jam_recomp_rt.psi_m.Runtime R) (hrt : Refines.JamRecompRt.NativeRuntime' target rtI)
    {S : jam_ring.srs.Srs} {srs : JamCrypto.Ring.Srs}
    (hSrs : Refines.JamRing.SrsRepr S srs) (dom : Usize) (h : jam_hash.sha512.Sha512Impl)
    (k : jam_hash.shake.Shake) (rp : jam_work.Params) (inv : jam_recomp_rt.invoke.Recomp R)
    (hd : dom.val = JAM.ringDomainOf (Work.paramsOf rp))
    (chain : JAM.Chain) (ancestors : Slice jam_codec.Header)
    (hanc : chain.ancestors = ancestors.val.map header)
    (root xh : Std.Array U8 32#usize) (s : state.State) (b : jam_codec.Block)
    (hfit : ∀ g ∈ ancestors.val ++ [b.header], (header g).encode.length ≤ Usize.max)
    (hroot : hashList root = (stateOf s).root) (hxh : hashList xh = (blockOf b).extrinsic.hash)
    (hsort : BlockSorted b) (hs : StateInvR s)
    (hu : (header b.header).encodeUnsigned.length + 300 ≤ Usize.max)
    (h64 : 2 ^ 32 < Usize.max)
    (hP : Refines.JamBlock.ParamsOK (Work.paramsOf rp))
    (hall : ∀ g ∈ b.extrinsic.guarantees.val, Refines.JamReports.GuaranteeOk g)
    (hI : Spec.StateInv.StateInv (Work.paramsOf rp) (stateOf s))
    (hBA : Refines.JamBlock.Discharge.BlockAccOK (Work.paramsOf rp) (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp)))
      chain (stateOf s) (blockOf b))
    (hAC : Refines.JamBlock.Discharge.AcctCap (Work.paramsOf rp) (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp)))
      chain (stateOf s) (blockOf b))
    (hxfit : (blockOf b).extrinsic.encode.length ≤ Usize.max) :
    import.import_block_with Refines.JamBlock.Closed.blakeProved Refines.JamBlock.Closed.keccakProved
        Refines.JamBlock.Closed.edProved Refines.JamBlock.Closed.vrfProved Refines.JamBlock.Closed.ringProved
        (jam_recomp_rt.invoke.Recomp.Insts.Jam_accumulateInvokeInvokeNativeMem rtI)
        jam_recomp_rt.native_mem.NativeMem.Insts.Jam_pvmMemMem rp ⟨S, dom, h, k⟩ inv ancestors root xh s b ⦃ p =>
      Lifts (fun st : state.State × jam_block.ImportTrace => (stateOf st.1, importTrace st.2)) p.1
        (JAM.importBlockWith (Work.paramsOf rp) (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp)))
          chain (stateOf s) (blockOf b)) ∧
      ∀ st, p.1 = .Ok st → StateInvR st.1 ∧ ∀ r ∈ st.2.available.val, Bridge.ReportSorted r ⦄ :=
  Refines.JamBlock.Closed.import_block_spec_pvm_inv_tr _ _ hSrs dom h k rp inv hd chain ancestors hanc root xh s b hfit hroot hxh hsort hs
    hu Refines.JamRecompRt.nativeRel (invokeRefinesInv_recomp_arm64 rtI hrt h64)
    Refines.JamRecompRt.native_memOK h64 hP hall hI hBA hAC hxfit

/-- **`import_block_spec` over the model runtime**: `hrt` discharged by
    `Recomp.Arm64.Model.modelRuntime_ok`, so the runtime hypothesis is satisfiable. -/
theorem import_block_spec_model {S : jam_ring.srs.Srs} {srs : JamCrypto.Ring.Srs}
    (hSrs : Refines.JamRing.SrsRepr S srs) (dom : Usize) (h : jam_hash.sha512.Sha512Impl)
    (k : jam_hash.shake.Shake) (rp : jam_work.Params) (h64 : 2 ^ 32 < Usize.max)
    (inv : jam_recomp_rt.invoke.Recomp (List (BitVec 8)))
    (hd : dom.val = JAM.ringDomainOf (Work.paramsOf rp))
    (chain : JAM.Chain) (ancestors : Slice jam_codec.Header)
    (hanc : chain.ancestors = ancestors.val.map header)
    (root xh : Std.Array U8 32#usize) (s : state.State) (b : jam_codec.Block)
    (hfit : ∀ g ∈ ancestors.val ++ [b.header], (header g).encode.length ≤ Usize.max)
    (hroot : hashList root = (stateOf s).root) (hxh : hashList xh = (blockOf b).extrinsic.hash)
    (hsort : BlockSorted b) (hs : StateInvR s)
    (hu : (header b.header).encodeUnsigned.length + 300 ≤ Usize.max)
    (hP : Refines.JamBlock.ParamsOK (Work.paramsOf rp))
    (hall : ∀ g ∈ b.extrinsic.guarantees.val, Refines.JamReports.GuaranteeOk g)
    (hI : Spec.StateInv.StateInv (Work.paramsOf rp) (stateOf s))
    (hBA : Refines.JamBlock.Discharge.BlockAccOK (Work.paramsOf rp) (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp)))
      chain (stateOf s) (blockOf b))
    (hAC : Refines.JamBlock.Discharge.AcctCap (Work.paramsOf rp) (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp)))
      chain (stateOf s) (blockOf b))
    (hxfit : (blockOf b).extrinsic.encode.length ≤ Usize.max) :
    import.import_block_with Refines.JamBlock.Closed.blakeProved Refines.JamBlock.Closed.keccakProved
        Refines.JamBlock.Closed.edProved Refines.JamBlock.Closed.vrfProved Refines.JamBlock.Closed.ringProved
        (jam_recomp_rt.invoke.Recomp.Insts.Jam_accumulateInvokeInvokeNativeMem (Model.modelRuntime h64))
        jam_recomp_rt.native_mem.NativeMem.Insts.Jam_pvmMemMem rp ⟨S, dom, h, k⟩ inv ancestors root xh s b ⦃ p =>
      Lifts (fun st : state.State × jam_block.ImportTrace => (stateOf st.1, importTrace st.2)) p.1
        (JAM.importBlockWith (Work.paramsOf rp) (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp)))
          chain (stateOf s) (blockOf b)) ∧
      ∀ st, p.1 = .Ok st → StateInvR st.1 ∧ ∀ r ∈ st.2.available.val, Bridge.ReportSorted r ⦄ :=
  import_block_spec _ (Model.modelRuntime_ok h64) hSrs dom h k rp inv hd chain ancestors hanc root xh s b
    hfit hroot hxh hsort hs hu h64 hP hall hI hBA hAC hxfit

/-- **Block import along a chain, Ψ_M on the ARM64 native recompiler.**
    `Refines.JamBlock.Chain.import_chain_spec_pvm` with Ψ_M the recompiler over `rtI` meeting
    `NativeRuntime′` (H6, trusted) on the native memory; as `import_chain_spec_interp` plus `hrt`. Also
    trusts the LNSym AArch64 model. -/
theorem import_chain_spec {R : Type} (rtI : jam_recomp_rt.psi_m.Runtime R)
    (hrt : Refines.JamRecompRt.NativeRuntime' target rtI)
    {S : jam_ring.srs.Srs} {srs : JamCrypto.Ring.Srs}
    (hSrs : Refines.JamRing.SrsRepr S srs) (dom : Usize) (h : jam_hash.sha512.Sha512Impl)
    (k : jam_hash.shake.Shake) (rp : jam_work.Params)
    (hd : dom.val = JAM.ringDomainOf (Work.paramsOf rp)) (h64 : 2 ^ 32 < Usize.max)
    (hP : Refines.JamBlock.ParamsOK (Work.paramsOf rp)) (hE : 0 < (Work.paramsOf rp).epochLen)
    (rootOf : state.State → Std.Array U8 32#usize)
    (blocks : List (jam_codec.Block × Std.Array U8 32#usize)) (inv : jam_recomp_rt.invoke.Recomp R)
    (chain : JAM.Chain) (anc : List jam_codec.Header) (s : state.State)
    (hanc : chain.ancestors = anc.map header) (hs : StateInvR s)
    (hI : Spec.StateInv.StateInv (Work.paramsOf rp) (stateOf s))
    (hlen : anc.length + blocks.length ≤ Usize.max)
    (hfit : ∀ g ∈ anc ++ blocks.map (fun bx => bx.1.header), (header g).encode.length ≤ Usize.max)
    (hblk : ∀ bx ∈ blocks, Refines.JamBlock.Chain.BlockOK bx)
    (hC : Refines.JamBlock.Chain.ChainOK (Work.paramsOf rp)
      (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp))) rootOf chain (stateOf s) blocks) :
    Refines.JamBlock.Chain.importChainR Refines.JamBlock.Closed.blakeProved
        Refines.JamBlock.Closed.keccakProved Refines.JamBlock.Closed.edProved
        Refines.JamBlock.Closed.vrfProved Refines.JamBlock.Closed.ringProved
        (jam_recomp_rt.invoke.Recomp.Insts.Jam_accumulateInvokeInvokeNativeMem rtI)
        jam_recomp_rt.native_mem.NativeMem.Insts.Jam_pvmMemMem rp ⟨S, dom, h, k⟩ rootOf inv anc s blocks ⦃ p =>
      Lifts (fun st : state.State × List jam_block.ImportTrace => (stateOf st.1, st.2.map importTrace)) p.1
        (JAM.importChainWith (Work.paramsOf rp)
          (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp))) chain (stateOf s)
          (blocks.map (fun bx => blockOf bx.1))) ∧
        ∀ st, p.1 = .Ok st → StateInvR st.1 ∧ ∀ tr ∈ st.2, ∀ r ∈ tr.available.val, Bridge.ReportSorted r ⦄ :=
  Refines.JamBlock.Chain.import_chain_spec_pvm _ _ hSrs dom h k rp hd Refines.JamRecompRt.nativeRel
    (invokeRefinesInv_recomp_arm64 rtI hrt h64) Refines.JamRecompRt.native_memOK h64 hP hE rootOf blocks
    inv chain anc s hanc hs hI hlen hfit hblk hC

/-! ## Through the `import_block` wrapper

The wrapper computes the state root, the extrinsic hash and the ring domain itself, so `hroot`, `hxh`
and `hd` are gone; `hser` (`SerialFits`) and `hxparts` take their place (`Refines.JamBlock.Wrapper`). -/

/-- **The `import_block` wrapper, Ψ_M on the ARM64 native recompiler.**
    `Refines.JamBlock.Wrapper.import_block_spec_pvm` with Ψ_M the recompiler over a runtime `rtI` meeting
    `NativeRuntime′` (H6, trusted) on the native memory; as `Wrapper.import_block_spec_interp` plus `hrt`.
    Also trusts the LNSym AArch64 model. -/
theorem import_block_wrapper_spec {R : Type} (rtI : jam_recomp_rt.psi_m.Runtime R)
    (hrt : Refines.JamRecompRt.NativeRuntime' target rtI)
    {S : jam_ring.srs.Srs} {srs : JamCrypto.Ring.Srs}
    (hSrs : Refines.JamRing.SrsRepr S srs) (h : jam_hash.sha512.Sha512Impl)
    (k : jam_hash.shake.Shake) (rp : jam_work.Params) (inv : jam_recomp_rt.invoke.Recomp R)
    (chain : JAM.Chain) (ancestors : Slice jam_codec.Header)
    (hanc : chain.ancestors = ancestors.val.map header)
    (s : state.State) (b : jam_codec.Block)
    (hfit : ∀ g ∈ ancestors.val ++ [b.header], (header g).encode.length ≤ Usize.max)
    (hsort : BlockSorted b) (hs : StateInvR s)
    (hser : Refines.JamBlock.StateRoot.SerialFits s)
    (hxparts : ((blockOf b).extrinsic.hashParts.map List.length).sum +
      (blockOf b).extrinsic.encode.length ≤ Usize.max)
    (hu : (header b.header).encodeUnsigned.length + 300 ≤ Usize.max)
    (h64 : 2 ^ 32 < Usize.max)
    (hP : Refines.JamBlock.ParamsOK (Work.paramsOf rp))
    (hgfit : ∀ g ∈ b.extrinsic.guarantees.val, (Bridge.workReport g.report).encode.length ≤ Usize.max)
    (hI : Spec.StateInv.StateInv (Work.paramsOf rp) (stateOf s))
    (hBA : Refines.JamBlock.Discharge.BlockAccOK (Work.paramsOf rp)
      (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp))) chain (stateOf s) (blockOf b))
    (hAC : Refines.JamBlock.Discharge.AcctCap (Work.paramsOf rp)
      (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp))) chain (stateOf s) (blockOf b)) :
    import.import_block (jam_recomp_rt.invoke.Recomp.Insts.Jam_accumulateInvokeInvokeNativeMem rtI)
        jam_recomp_rt.native_mem.NativeMem.Insts.Jam_pvmMemMem rp S h k inv ancestors s b ⦃ p =>
      Lifts (fun st : state.State × jam_block.ImportTrace => (stateOf st.1, importTrace st.2)) p.1
        (JAM.importBlockWith (Work.paramsOf rp) (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp)))
          chain (stateOf s) (blockOf b)) ∧
      ∀ st, p.1 = .Ok st → StateInvR st.1 ∧ ∀ r ∈ st.2.available.val, Bridge.ReportSorted r ⦄ :=
  Refines.JamBlock.Wrapper.import_block_spec_pvm_tr _ _ hSrs h k rp inv chain ancestors hanc s b hfit hsort hs
    hser hxparts hu Refines.JamRecompRt.nativeRel (invokeRefinesInv_recomp_arm64 rtI hrt h64)
    Refines.JamRecompRt.native_memOK h64 hP hgfit hI hBA hAC

/-- **`import_block_wrapper_spec` over the model runtime**: `hrt` discharged by
    `Recomp.Arm64.Model.modelRuntime_ok`, so the runtime hypothesis is satisfiable. -/
theorem import_block_wrapper_spec_model {S : jam_ring.srs.Srs} {srs : JamCrypto.Ring.Srs}
    (hSrs : Refines.JamRing.SrsRepr S srs) (h : jam_hash.sha512.Sha512Impl)
    (k : jam_hash.shake.Shake) (rp : jam_work.Params) (h64 : 2 ^ 32 < Usize.max)
    (inv : jam_recomp_rt.invoke.Recomp (List (BitVec 8)))
    (chain : JAM.Chain) (ancestors : Slice jam_codec.Header)
    (hanc : chain.ancestors = ancestors.val.map header)
    (s : state.State) (b : jam_codec.Block)
    (hfit : ∀ g ∈ ancestors.val ++ [b.header], (header g).encode.length ≤ Usize.max)
    (hsort : BlockSorted b) (hs : StateInvR s)
    (hser : Refines.JamBlock.StateRoot.SerialFits s)
    (hxparts : ((blockOf b).extrinsic.hashParts.map List.length).sum +
      (blockOf b).extrinsic.encode.length ≤ Usize.max)
    (hu : (header b.header).encodeUnsigned.length + 300 ≤ Usize.max)
    (hP : Refines.JamBlock.ParamsOK (Work.paramsOf rp))
    (hgfit : ∀ g ∈ b.extrinsic.guarantees.val, (Bridge.workReport g.report).encode.length ≤ Usize.max)
    (hI : Spec.StateInv.StateInv (Work.paramsOf rp) (stateOf s))
    (hBA : Refines.JamBlock.Discharge.BlockAccOK (Work.paramsOf rp)
      (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp))) chain (stateOf s) (blockOf b))
    (hAC : Refines.JamBlock.Discharge.AcctCap (Work.paramsOf rp)
      (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp))) chain (stateOf s) (blockOf b)) :
    import.import_block
        (jam_recomp_rt.invoke.Recomp.Insts.Jam_accumulateInvokeInvokeNativeMem (Model.modelRuntime h64))
        jam_recomp_rt.native_mem.NativeMem.Insts.Jam_pvmMemMem rp S h k inv ancestors s b ⦃ p =>
      Lifts (fun st : state.State × jam_block.ImportTrace => (stateOf st.1, importTrace st.2)) p.1
        (JAM.importBlockWith (Work.paramsOf rp) (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp)))
          chain (stateOf s) (blockOf b)) ∧
      ∀ st, p.1 = .Ok st → StateInvR st.1 ∧ ∀ r ∈ st.2.available.val, Bridge.ReportSorted r ⦄ :=
  import_block_wrapper_spec _ (Model.modelRuntime_ok h64) hSrs h k rp inv chain ancestors hanc s b hfit
    hsort hs hser hxparts hu h64 hP hgfit hI hBA hAC

/-- **Block import along a chain through the wrapper, Ψ_M on the ARM64 native recompiler.**
    `Refines.JamBlock.ChainWrapper.import_chain_spec_pvm` with the recompiler over `rtI` meeting
    `NativeRuntime′` (H6, trusted); as `ChainWrapper.import_chain_spec_interp` plus `hrt`. Also trusts the
    LNSym AArch64 model. -/
theorem import_chain_wrapper_spec {R : Type} (rtI : jam_recomp_rt.psi_m.Runtime R)
    (hrt : Refines.JamRecompRt.NativeRuntime' target rtI)
    {S : jam_ring.srs.Srs} {srs : JamCrypto.Ring.Srs}
    (hSrs : Refines.JamRing.SrsRepr S srs) (h : jam_hash.sha512.Sha512Impl)
    (k : jam_hash.shake.Shake) (rp : jam_work.Params) (h64 : 2 ^ 32 < Usize.max)
    (hP : Refines.JamBlock.ParamsOK (Work.paramsOf rp)) (hE : 0 < (Work.paramsOf rp).epochLen)
    (blocks : List jam_codec.Block) (inv : jam_recomp_rt.invoke.Recomp R)
    (chain : JAM.Chain) (anc : List jam_codec.Header) (s : state.State)
    (hanc : chain.ancestors = anc.map header) (hs : StateInvR s)
    (hI : Spec.StateInv.StateInv (Work.paramsOf rp) (stateOf s))
    (hlen : anc.length + blocks.length ≤ Usize.max)
    (hfit : ∀ g ∈ anc ++ blocks.map (·.header), (header g).encode.length ≤ Usize.max)
    (hblk : ∀ b ∈ blocks, Refines.JamBlock.ChainWrapper.WBlockOK b)
    (hC : Refines.JamBlock.ChainWrapper.WChainOK (Work.paramsOf rp)
      (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp))) chain (stateOf s) blocks) :
    Refines.JamBlock.ChainWrapper.importChain
        (jam_recomp_rt.invoke.Recomp.Insts.Jam_accumulateInvokeInvokeNativeMem rtI)
        jam_recomp_rt.native_mem.NativeMem.Insts.Jam_pvmMemMem rp S h k inv anc s blocks ⦃ p =>
      Lifts (fun st : state.State × List jam_block.ImportTrace => (stateOf st.1, st.2.map importTrace)) p.1
        (JAM.importChainWith (Work.paramsOf rp)
          (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp))) chain (stateOf s) (blocks.map blockOf)) ∧
        ∀ st, p.1 = .Ok st → StateInvR st.1 ∧ ∀ tr ∈ st.2, ∀ r ∈ tr.available.val, Bridge.ReportSorted r ⦄ :=
  Refines.JamBlock.ChainWrapper.import_chain_spec_pvm _ _ hSrs h k rp Refines.JamRecompRt.nativeRel
    (invokeRefinesInv_recomp_arm64 rtI hrt h64) Refines.JamRecompRt.native_memOK h64 hP hE blocks inv chain
    anc s hanc hs hI hlen hfit hblk hC

end Recomp.Arm64
