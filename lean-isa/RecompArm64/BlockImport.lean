import RecompArm64.Runtime
import Refines.JamBlock.Closed

/-! # Block import with the ARM64 recompiler

`Refines.JamBlock.Closed.import_block_spec_pvm` with Ψ_M fixed to the ARM64 recompiler
(`jam-recomp-rt`) on the native memory: `invokeRefinesInv_recomp_arm64` (over a runtime meeting the
trusted native runtime contract `NativeRuntime′`, H6) and `Refines.JamRecompRt.native_memOK`
discharge the Ψ_M hypotheses. Beyond the interpreter headline
(`Refines.JamBlock.Closed.import_block_spec_interp`) this trusts LNSym's ARM64 model and `hrt`. -/

open Aeneas Aeneas.Std jam_block Bridge Bridge.Block Spec.BlockImportClosed Refines.JamBlock.Closed

namespace Recomp.Arm64

/-- **Block import, fully closed (the ARM64 recompiler).** The Rust `import_block_with`, with every
    cryptographic primitive the proved instance and Ψ_M the ARM64 recompiler over the runtime `rtI`,
    returns jam-lean's `importBlockWith P (cryptoFor srs (ringDomainOf P))`. Hypotheses: those of
    `import_block_spec_interp`, plus `hrt : NativeRuntime′ target rtI` (H6, trusted). -/
theorem import_block_spec {R : Type} (rtI : jam_recomp_rt.psi_m.Runtime R)
    (hrt : Refines.JamRecompRt.NativeRuntime' target rtI)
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
    (hBA : Refines.JamBlock.Discharge.BlockAccOK (Work.paramsOf rp)
      (JAM.cryptoFor srs (ringDomainOf (Work.paramsOf rp))) chain (stateOf s) (blockOf b))
    (hAC : Refines.JamBlock.Discharge.AcctCap (Work.paramsOf rp)
      (JAM.cryptoFor srs (ringDomainOf (Work.paramsOf rp))) chain (stateOf s) (blockOf b))
    (hxfit : (blockOf b).extrinsic.encode.length ≤ Usize.max) :
    import.import_block_with blakeProved keccakProved edProved vrfProved ringProved
        (jam_recomp_rt.invoke.Recomp.Insts.Jam_accumulateInvokeInvokeNativeMem rtI)
        jam_recomp_rt.native_mem.NativeMem.Insts.Jam_pvmMemMem rp ⟨S, dom, h, k⟩ inv ancestors root xh s b
        ⦃ p =>
      Lifts (fun st : state.State × jam_block.ImportTrace => (stateOf st.1, importTrace st.2)) p.1
        (JAM.importBlockWith (Work.paramsOf rp) (JAM.cryptoFor srs (ringDomainOf (Work.paramsOf rp)))
          chain (stateOf s) (blockOf b)) ⦄ :=
  import_block_spec_pvm _ _ hSrs dom h k rp inv hd chain ancestors hanc root xh s b hfit hroot hxh hsort hs
    hcap hu Refines.JamRecompRt.nativeRel (invokeRefinesInv_recomp_arm64 rtI hrt h64)
    Refines.JamRecompRt.native_memOK h64 hP hall hI hBA hAC hxfit

end Recomp.Arm64
