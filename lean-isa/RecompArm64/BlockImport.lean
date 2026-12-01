import RecompArm64.Runtime
import RecompArm64.ModelCall
import Refines.JamBlock.Closed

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
    (hd : dom.val = ringDomainOf (Work.paramsOf rp))
    (chain : JAM.Chain) (ancestors : Slice jam_codec.Header)
    (hanc : chain.ancestors = ancestors.val.map header)
    (root xh : Std.Array U8 32#usize) (s : state.State) (b : jam_codec.Block)
    (hfit : ∀ g ∈ ancestors.val ++ [b.header], (header g).encode.length ≤ Usize.max)
    (hroot : hashList root = (stateOf s).root) (hxh : hashList xh = (blockOf b).extrinsic.hash)
    (hsort : BlockSorted b) (hs : StateInvR s) (hcap : Bridge.StateCap s.disputes)
    (hu : (header b.header).encodeUnsigned.length + 300 ≤ Usize.max)
    (h64 : 2 ^ 32 < Usize.max)
    (hP : Refines.JamBlock.ParamsOK (Work.paramsOf rp))
    (hall : ∀ g ∈ b.extrinsic.guarantees.val, Refines.JamReports.GuaranteeOk g)
    (hI : Spec.StateInv.StateInv (Work.paramsOf rp) (stateOf s))
    (hBA : Refines.JamBlock.Discharge.BlockAccOK (Work.paramsOf rp) (JAM.cryptoFor srs (ringDomainOf (Work.paramsOf rp)))
      chain (stateOf s) (blockOf b))
    (hAC : Refines.JamBlock.Discharge.AcctCap (Work.paramsOf rp) (JAM.cryptoFor srs (ringDomainOf (Work.paramsOf rp)))
      chain (stateOf s) (blockOf b))
    (hxfit : (blockOf b).extrinsic.encode.length ≤ Usize.max) :
    import.import_block_with Refines.JamBlock.Closed.blakeProved Refines.JamBlock.Closed.keccakProved
        Refines.JamBlock.Closed.edProved Refines.JamBlock.Closed.vrfProved Refines.JamBlock.Closed.ringProved
        (jam_recomp_rt.invoke.Recomp.Insts.Jam_accumulateInvokeInvokeNativeMem rtI)
        jam_recomp_rt.native_mem.NativeMem.Insts.Jam_pvmMemMem rp ⟨S, dom, h, k⟩ inv ancestors root xh s b ⦃ p =>
      Lifts (fun st : state.State × jam_block.ImportTrace => (stateOf st.1, importTrace st.2)) p.1
        (JAM.importBlockWith (Work.paramsOf rp) (JAM.cryptoFor srs (ringDomainOf (Work.paramsOf rp)))
          chain (stateOf s) (blockOf b)) ⦄ :=
  Refines.JamBlock.Closed.import_block_spec_pvm _ _ hSrs dom h k rp inv hd chain ancestors hanc root xh s b hfit hroot hxh hsort hs
    hcap hu Refines.JamRecompRt.nativeRel (invokeRefinesInv_recomp_arm64 rtI hrt h64)
    Refines.JamRecompRt.native_memOK h64 hP hall hI hBA hAC hxfit

/-- **`import_block_spec` over the model runtime**: `hrt` discharged by
    `Recomp.Arm64.Model.modelRuntime_ok`, so the runtime hypothesis is satisfiable. -/
theorem import_block_spec_model {S : jam_ring.srs.Srs} {srs : JamCrypto.Ring.Srs}
    (hSrs : Refines.JamRing.SrsRepr S srs) (dom : Usize) (h : jam_hash.sha512.Sha512Impl)
    (k : jam_hash.shake.Shake) (rp : jam_work.Params) (h64 : 2 ^ 32 < Usize.max)
    (inv : jam_recomp_rt.invoke.Recomp (List (BitVec 8)))
    (hd : dom.val = ringDomainOf (Work.paramsOf rp))
    (chain : JAM.Chain) (ancestors : Slice jam_codec.Header)
    (hanc : chain.ancestors = ancestors.val.map header)
    (root xh : Std.Array U8 32#usize) (s : state.State) (b : jam_codec.Block)
    (hfit : ∀ g ∈ ancestors.val ++ [b.header], (header g).encode.length ≤ Usize.max)
    (hroot : hashList root = (stateOf s).root) (hxh : hashList xh = (blockOf b).extrinsic.hash)
    (hsort : BlockSorted b) (hs : StateInvR s) (hcap : Bridge.StateCap s.disputes)
    (hu : (header b.header).encodeUnsigned.length + 300 ≤ Usize.max)
    (hP : Refines.JamBlock.ParamsOK (Work.paramsOf rp))
    (hall : ∀ g ∈ b.extrinsic.guarantees.val, Refines.JamReports.GuaranteeOk g)
    (hI : Spec.StateInv.StateInv (Work.paramsOf rp) (stateOf s))
    (hBA : Refines.JamBlock.Discharge.BlockAccOK (Work.paramsOf rp) (JAM.cryptoFor srs (ringDomainOf (Work.paramsOf rp)))
      chain (stateOf s) (blockOf b))
    (hAC : Refines.JamBlock.Discharge.AcctCap (Work.paramsOf rp) (JAM.cryptoFor srs (ringDomainOf (Work.paramsOf rp)))
      chain (stateOf s) (blockOf b))
    (hxfit : (blockOf b).extrinsic.encode.length ≤ Usize.max) :
    import.import_block_with Refines.JamBlock.Closed.blakeProved Refines.JamBlock.Closed.keccakProved
        Refines.JamBlock.Closed.edProved Refines.JamBlock.Closed.vrfProved Refines.JamBlock.Closed.ringProved
        (jam_recomp_rt.invoke.Recomp.Insts.Jam_accumulateInvokeInvokeNativeMem (Model.modelRuntime h64))
        jam_recomp_rt.native_mem.NativeMem.Insts.Jam_pvmMemMem rp ⟨S, dom, h, k⟩ inv ancestors root xh s b ⦃ p =>
      Lifts (fun st : state.State × jam_block.ImportTrace => (stateOf st.1, importTrace st.2)) p.1
        (JAM.importBlockWith (Work.paramsOf rp) (JAM.cryptoFor srs (ringDomainOf (Work.paramsOf rp)))
          chain (stateOf s) (blockOf b)) ⦄ :=
  import_block_spec _ (Model.modelRuntime_ok h64) hSrs dom h k rp inv hd chain ancestors hanc root xh s b
    hfit hroot hxh hsort hs hcap hu h64 hP hall hI hBA hAC hxfit

end Recomp.Arm64
