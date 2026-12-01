import Refines.JamBlock.Discharge
import Refines.JamSafrole.Instances
import Refines.JamEd25519.Verify
import Refines.JamHash.Keccak
import Refines.JamAccumulate.InvokeInv
import Refines.JamPvm.Mem
import Spec.BlockImportClosed
import Spec.Instances
import Refines.JamRing.Root

/-! # Block import with the crypto fixed to the proved instances

`import_block_with_spec` (`Refines.JamBlock.Discharge`) takes every cryptographic primitive as a
parameter with a refinement hypothesis. Here each parameter is the proved Rust instance and each
refinement hypothesis is discharged by its theorem, so the target is jam-lean's closed crypto model
`JAM.cryptoFor srs (JAM.ringDomainOf P)`:

* Blake2b-256: `jam_hash::Blake2b` (`blake2b_hashRefines`);
* Keccak-256: `jam_hash::Keccak` (`keccak_keccakRefines`);
* Ed25519: `jam_ed25519::Zip215<Sha512Impl>` (`zip215_edVerifyRefines_sha512`);
* the Bandersnatch Thin VRF: `jam_safrole::instances::Vrf<Sha512Impl>` (`vrf_refines_proved`);
* the ring VRF: `jam_safrole::instances::Ring<Sha512Impl, Shake>` over a parsed SRS `S` and the
  domain `dom` (`ring_refines_proved`; `SrsRepr S srs` from `srs::parse`, `Refines.JamRing.srs_parse_spec`).

`import_block_spec_pvm` keeps Ψ_M (`Invoke`/`Mem`) a parameter; `import_block_spec_interp` fixes it
to the proved PVM interpreter on the page memory. -/

open Aeneas Aeneas.Std Result jam_block Bridge Bridge.Block Spec.BlockImportClosed

namespace Refines.JamBlock.Closed

/-- The proved Blake2b-256 instance. -/
abbrev blakeProved := jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256
/-- The proved Keccak-256 instance. -/
abbrev keccakProved := jam_hash.keccak.Keccak.Insts.Jam_hashKeccak256
/-- The proved Ed25519 (ZIP-215) verifier, over the proved SHA-512. -/
abbrev edProved := jam_ed25519.Zip215.Insts.Jam_ed25519EdVerify jam_hash.sha512.Sha512Impl.Insts.Jam_hashSha512
/-- The proved Thin VRF instance. -/
abbrev vrfProved := Refines.JamSafrole.vrfInst Refines.JamSafrole.sha512Proved
/-- The proved ring VRF instance. -/
abbrev ringProved := Refines.JamSafrole.ringInst Refines.JamSafrole.sha512Proved Refines.JamSafrole.shake128Proved

/-- The ring domain the chain's parameters fix lies in the range the proved ring instance supports,
    by `ParamsOK.ringFits`. -/
theorem domOK_of {rp : jam_work.Params} (hP : ParamsOK (Work.paramsOf rp)) (dom : Usize)
    (hd : dom.val = JAM.ringDomainOf (Work.paramsOf rp)) : Refines.JamSafrole.DomOK dom := by
  have := Spec.Instances.domainSize_bounds _ hP.ringFits
  rw [Spec.BlockImportClosed.ringDomainOf_eq] at hd
  exact ⟨hd ▸ this.1, hd ▸ this.2⟩

/-- **The wrapper's ring domain.** `jam_ring::root::domain_size(3 · core_count)` is
    `JAM.ringDomainOf P`, for every parameter set with `ParamsOK` (by `ringFits`, 3C + 257 ≤ 2^16, within
    `domain_size_spec`'s range): the domain the `import_block` wrapper computes is the one the closed
    theorems target, discharging their `hd`. -/
theorem ring_domain_spec (rp : jam_work.Params) (hP : Refines.JamBlock.ParamsOK (Work.paramsOf rp))
    (n : Usize) (hn : n.val = 3 * rp.core_count.val) :
    jam_ring.root.domain_size n ⦃ r => r.val = JAM.ringDomainOf (Work.paramsOf rp) ⦄ := by
  have hf := hP.ringFits
  simp only [Work.paramsOf] at hf
  apply WP.spec_mono (Refines.JamRing.domain_size_spec n (by omega))
  intro r hr
  rw [hr, hn]; rfl

/-- `import_block_spec_pvm` (below), also exporting `StateInvR` of the Rust post-state, for chaining
    blocks (`Discharge.import_block_with_spec_inv`). -/
theorem import_block_spec_pvm_inv_tr {I M : Type} (invI : jam_accumulate.invoke.Invoke I M)
    (memI : jam_pvm.mem.Mem M) {S : jam_ring.srs.Srs} {srs : JamCrypto.Ring.Srs}
    (hSrs : Refines.JamRing.SrsRepr S srs) (dom : Usize) (h : jam_hash.sha512.Sha512Impl)
    (k : jam_hash.shake.Shake) (rp : jam_work.Params) (inv : I)
    (hd : dom.val = JAM.ringDomainOf (Work.paramsOf rp))
    (chain : JAM.Chain) (ancestors : Slice jam_codec.Header)
    (hanc : chain.ancestors = ancestors.val.map header)
    (root xh : Std.Array U8 32#usize) (s : state.State) (b : jam_codec.Block)
    (hfit : ∀ g ∈ ancestors.val ++ [b.header], (header g).encode.length ≤ Usize.max)
    (hroot : hashList root = (stateOf s).root) (hxh : hashList xh = (blockOf b).extrinsic.hash)
    (hsort : BlockSorted b) (hs : StateInvR s)
    (hu : (header b.header).encodeUnsigned.length + 300 ≤ Usize.max)
    (Rm : M → PVM.Memory → Prop)
    (hinv : Refines.JamAccumulate.InvokeRefinesInv invI Rm) (hok : Bridge.Pvm.MemOK memI Rm)
    (h64 : 2 ^ 32 < Usize.max)
    (hP : Refines.JamBlock.ParamsOK (Work.paramsOf rp))
    (hall : ∀ g ∈ b.extrinsic.guarantees.val, Refines.JamReports.GuaranteeOk g)
    (hI : Spec.StateInv.StateInv (Work.paramsOf rp) (stateOf s))
    (hBA : Discharge.BlockAccOK (Work.paramsOf rp) (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp)))
      chain (stateOf s) (blockOf b))
    (hAC : Discharge.AcctCap (Work.paramsOf rp) (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp)))
      chain (stateOf s) (blockOf b))
    (hxfit : (blockOf b).extrinsic.encode.length ≤ Usize.max) :
    import.import_block_with blakeProved keccakProved edProved vrfProved ringProved invI memI rp
        ⟨S, dom, h, k⟩ inv ancestors root xh s b ⦃ p =>
      Lifts (fun st : state.State × jam_block.ImportTrace => (stateOf st.1, importTrace st.2)) p.1
        (JAM.importBlockWith (Work.paramsOf rp) (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp)))
          chain (stateOf s) (blockOf b)) ∧
      ∀ st, p.1 = .Ok st → StateInvR st.1 ∧ ∀ r ∈ st.2.available.val, ReportSorted r ⦄ := by
  have hR := Refines.JamSafrole.ring_refines_proved hSrs dom (domOK_of hP dom hd) h k
  rw [hd] at hR
  have hE : EdVerifyRefines edProved.ed_verify (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp))) := by
    have := Refines.JamEd25519.zip215_edVerifyRefines_sha512 srs
    unfold EdVerifyRefines at this ⊢
    rwa [JAM.cryptoFor_edVerify]
  exact Discharge.import_block_with_spec_inv_tr blakeProved keccakProved edProved vrfProved ringProved invI memI
    Refines.JamHash.Blake2b.blake2b_hashRefines rp ⟨S, dom, h, k⟩ inv _ chain ancestors hanc root xh s b
    hfit hroot hxh hsort hs hE hR
    (Refines.JamSafrole.vrf_refines_proved srs _) hu Rm hinv hok
    Refines.JamHash.Keccak.keccak_keccakRefines h64 hP hall hI hBA hAC hxfit

/-- `import_block_spec_pvm_inv_tr` without the trace conjunct (the original statement). -/
theorem import_block_spec_pvm_inv {I M : Type} (invI : jam_accumulate.invoke.Invoke I M)
    (memI : jam_pvm.mem.Mem M) {S : jam_ring.srs.Srs} {srs : JamCrypto.Ring.Srs}
    (hSrs : Refines.JamRing.SrsRepr S srs) (dom : Usize) (h : jam_hash.sha512.Sha512Impl)
    (k : jam_hash.shake.Shake) (rp : jam_work.Params) (inv : I)
    (hd : dom.val = JAM.ringDomainOf (Work.paramsOf rp))
    (chain : JAM.Chain) (ancestors : Slice jam_codec.Header)
    (hanc : chain.ancestors = ancestors.val.map header)
    (root xh : Std.Array U8 32#usize) (s : state.State) (b : jam_codec.Block)
    (hfit : ∀ g ∈ ancestors.val ++ [b.header], (header g).encode.length ≤ Usize.max)
    (hroot : hashList root = (stateOf s).root) (hxh : hashList xh = (blockOf b).extrinsic.hash)
    (hsort : BlockSorted b) (hs : StateInvR s)
    (hu : (header b.header).encodeUnsigned.length + 300 ≤ Usize.max)
    (Rm : M → PVM.Memory → Prop)
    (hinv : Refines.JamAccumulate.InvokeRefinesInv invI Rm) (hok : Bridge.Pvm.MemOK memI Rm)
    (h64 : 2 ^ 32 < Usize.max)
    (hP : Refines.JamBlock.ParamsOK (Work.paramsOf rp))
    (hall : ∀ g ∈ b.extrinsic.guarantees.val, Refines.JamReports.GuaranteeOk g)
    (hI : Spec.StateInv.StateInv (Work.paramsOf rp) (stateOf s))
    (hBA : Discharge.BlockAccOK (Work.paramsOf rp) (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp)))
      chain (stateOf s) (blockOf b))
    (hAC : Discharge.AcctCap (Work.paramsOf rp) (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp)))
      chain (stateOf s) (blockOf b))
    (hxfit : (blockOf b).extrinsic.encode.length ≤ Usize.max) :
    import.import_block_with blakeProved keccakProved edProved vrfProved ringProved invI memI rp
        ⟨S, dom, h, k⟩ inv ancestors root xh s b ⦃ p =>
      Lifts (fun st : state.State × jam_block.ImportTrace => (stateOf st.1, importTrace st.2)) p.1
        (JAM.importBlockWith (Work.paramsOf rp) (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp)))
          chain (stateOf s) (blockOf b)) ∧
      ∀ st, p.1 = .Ok st → StateInvR st.1 ⦄ :=
  WP.spec_mono (import_block_spec_pvm_inv_tr invI memI hSrs dom h k rp inv hd chain ancestors hanc root xh s b hfit hroot hxh hsort hs hu Rm hinv hok h64 hP hall hI hBA hAC hxfit) (fun _ h => ⟨h.1, fun st hst => (h.2 st hst).1⟩)

/-- **Block import, every cryptographic primitive proved** (Ψ_M a parameter). The Rust
    `import_block_with`, instantiated with the proved Blake2b, Keccak, Ed25519, Thin VRF and ring
    VRF instances over the parsed SRS `S` and the ring domain `dom`, returns jam-lean's
    `importBlockWith P (cryptoFor srs (JAM.ringDomainOf P))`. The crypto hypotheses of
    `import_block_with_spec` are gone; `hSrs` (the SRS bytes parse to jam-lean's `srs`) and `hd`
    (`dom` is the chain's ring domain) replace them. -/
theorem import_block_spec_pvm {I M : Type} (invI : jam_accumulate.invoke.Invoke I M)
    (memI : jam_pvm.mem.Mem M) {S : jam_ring.srs.Srs} {srs : JamCrypto.Ring.Srs}
    (hSrs : Refines.JamRing.SrsRepr S srs) (dom : Usize) (h : jam_hash.sha512.Sha512Impl)
    (k : jam_hash.shake.Shake) (rp : jam_work.Params) (inv : I)
    (hd : dom.val = JAM.ringDomainOf (Work.paramsOf rp))
    (chain : JAM.Chain) (ancestors : Slice jam_codec.Header)
    (hanc : chain.ancestors = ancestors.val.map header)
    (root xh : Std.Array U8 32#usize) (s : state.State) (b : jam_codec.Block)
    (hfit : ∀ g ∈ ancestors.val ++ [b.header], (header g).encode.length ≤ Usize.max)
    (hroot : hashList root = (stateOf s).root) (hxh : hashList xh = (blockOf b).extrinsic.hash)
    (hsort : BlockSorted b) (hs : StateInvR s)
    (hu : (header b.header).encodeUnsigned.length + 300 ≤ Usize.max)
    (Rm : M → PVM.Memory → Prop)
    (hinv : Refines.JamAccumulate.InvokeRefinesInv invI Rm) (hok : Bridge.Pvm.MemOK memI Rm)
    (h64 : 2 ^ 32 < Usize.max)
    (hP : Refines.JamBlock.ParamsOK (Work.paramsOf rp))
    (hall : ∀ g ∈ b.extrinsic.guarantees.val, Refines.JamReports.GuaranteeOk g)
    (hI : Spec.StateInv.StateInv (Work.paramsOf rp) (stateOf s))
    (hBA : Discharge.BlockAccOK (Work.paramsOf rp) (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp)))
      chain (stateOf s) (blockOf b))
    (hAC : Discharge.AcctCap (Work.paramsOf rp) (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp)))
      chain (stateOf s) (blockOf b))
    (hxfit : (blockOf b).extrinsic.encode.length ≤ Usize.max) :
    import.import_block_with blakeProved keccakProved edProved vrfProved ringProved invI memI rp
        ⟨S, dom, h, k⟩ inv ancestors root xh s b ⦃ p =>
      Lifts (fun st : state.State × jam_block.ImportTrace => (stateOf st.1, importTrace st.2)) p.1
        (JAM.importBlockWith (Work.paramsOf rp) (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp)))
          chain (stateOf s) (blockOf b)) ⦄ :=
  WP.spec_mono (import_block_spec_pvm_inv invI memI hSrs dom h k rp inv hd chain ancestors hanc root xh s b hfit hroot hxh hsort hs hu Rm hinv hok h64 hP hall hI hBA hAC hxfit) (fun _ h => h.1)

/-- `import_block_spec_interp` (below), under its earlier name (the two now state the same thing). -/
theorem import_block_spec_interp_inv {S : jam_ring.srs.Srs} {srs : JamCrypto.Ring.Srs}
    (hSrs : Refines.JamRing.SrsRepr S srs) (dom : Usize) (h : jam_hash.sha512.Sha512Impl)
    (k : jam_hash.shake.Shake) (rp : jam_work.Params) (inv : jam_accumulate.invoke.Interp)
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
    (hBA : Discharge.BlockAccOK (Work.paramsOf rp) (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp)))
      chain (stateOf s) (blockOf b))
    (hAC : Discharge.AcctCap (Work.paramsOf rp) (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp)))
      chain (stateOf s) (blockOf b))
    (hxfit : (blockOf b).extrinsic.encode.length ≤ Usize.max) :
    import.import_block_with blakeProved keccakProved edProved vrfProved ringProved
        jam_accumulate.invoke.Interp.Insts.Jam_accumulateInvokeInvokeMemory
        jam_pvm.memory.Memory.Insts.Jam_pvmMemMem rp ⟨S, dom, h, k⟩ inv ancestors root xh s b ⦃ p =>
      Lifts (fun st : state.State × jam_block.ImportTrace => (stateOf st.1, importTrace st.2)) p.1
        (JAM.importBlockWith (Work.paramsOf rp) (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp)))
          chain (stateOf s) (blockOf b)) ∧
      ∀ st, p.1 = .Ok st → StateInvR st.1 ∧ ∀ r ∈ st.2.available.val, Bridge.ReportSorted r ⦄ :=
  import_block_spec_pvm_inv_tr _ _ hSrs dom h k rp inv hd chain ancestors hanc root xh s b hfit hroot hxh hsort hs
    hu Bridge.Pvm.memRel (Refines.JamAccumulate.invokeRefinesInv_interp h64)
    Refines.JamPvm.memory_memOK h64 hP hall hI hBA hAC hxfit

/-- **Block import, fully closed (the PVM interpreter).** As `import_block_spec_pvm`, with Ψ_M the
    proved PVM interpreter (`jam-pvm`) on the page memory: `invokeRefinesInv_interp` and
    `memory_memOK` discharge the Ψ_M hypotheses. Every cryptographic primitive and Ψ_M is proved;
    the hypotheses left are the state, block, parameter and capacity ones (README preconditions). On
    success it also exports `StateInvR` of the post-state and `ReportSorted` of the trace's reports, the
    invariants the bridges are injective under. -/
theorem import_block_spec_interp {S : jam_ring.srs.Srs} {srs : JamCrypto.Ring.Srs}
    (hSrs : Refines.JamRing.SrsRepr S srs) (dom : Usize) (h : jam_hash.sha512.Sha512Impl)
    (k : jam_hash.shake.Shake) (rp : jam_work.Params) (inv : jam_accumulate.invoke.Interp)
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
    (hBA : Discharge.BlockAccOK (Work.paramsOf rp) (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp)))
      chain (stateOf s) (blockOf b))
    (hAC : Discharge.AcctCap (Work.paramsOf rp) (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp)))
      chain (stateOf s) (blockOf b))
    (hxfit : (blockOf b).extrinsic.encode.length ≤ Usize.max) :
    import.import_block_with blakeProved keccakProved edProved vrfProved ringProved
        jam_accumulate.invoke.Interp.Insts.Jam_accumulateInvokeInvokeMemory
        jam_pvm.memory.Memory.Insts.Jam_pvmMemMem rp ⟨S, dom, h, k⟩ inv ancestors root xh s b ⦃ p =>
      Lifts (fun st : state.State × jam_block.ImportTrace => (stateOf st.1, importTrace st.2)) p.1
        (JAM.importBlockWith (Work.paramsOf rp) (JAM.cryptoFor srs (JAM.ringDomainOf (Work.paramsOf rp)))
          chain (stateOf s) (blockOf b)) ∧
      ∀ st, p.1 = .Ok st → StateInvR st.1 ∧ ∀ r ∈ st.2.available.val, Bridge.ReportSorted r ⦄ :=
  import_block_spec_interp_inv hSrs dom h k rp inv hd chain ancestors hanc root xh s b hfit hroot hxh hsort hs hu h64 hP hall hI hBA hAC hxfit

end Refines.JamBlock.Closed
