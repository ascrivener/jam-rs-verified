import Refines.JamBlock.Wrapper

/-! # The import trace's reports are sorted, and the result is pinned down by its bridge

The headline `Wrapper.import_block_spec_interp` states that the Rust `import_block` returns
jam-lean's `importBlockWith` through `Lifts (fun st => (stateOf st.1, importTrace st.2))`. A bridge
is only as strong as it is injective, and `importTrace` is injective only on traces whose reports
carry jam-codec's order invariants (`Bridge.ReportSorted`; `importTrace_injective_of_sorted`), as
`stateOf` is only on states carrying `StateInvR` (`stateOf_injective`).

* `import_block_trace_sorted`: on `Ok (σ′, tr)`, every report of `tr` (𝐑, the newly available
  reports) is `ReportSorted`. They are reports taken out of ρ by the assurances stage
  (`StageInv.assurances_stage_inv`), and `StateInvR.rho` makes every ρ report `ReportSorted`; the
  `_tr` variants of the layers below (`StagesPost.after_guarantees_spec_tr` up to
  `Wrapper.import_block_spec_pvm_tr`) carry the fact to the result.
* `import_block_lift_injective`: on `Ok st`, `st` is the only invariant-carrying candidate with the
  same image under the headline's lift map, so the headline's equality through the bridge determines
  the Rust `(σ′, tr)`.

Both take exactly the headline's hypotheses (they are read off the same proof, which needs each of
them to reach the `Ok` result). -/

open Aeneas Aeneas.Std Result jam_block Bridge Bridge.Block Spec.BlockImportClosed

namespace Refines.JamBlock.TraceSorted

/-- **The trace's reports are sorted.** Under the headline's hypotheses, when the Rust `import_block`
    returns `Ok (σ′, tr)`, every report in `tr.available` carries `Bridge.ReportSorted`. -/
theorem import_block_trace_sorted {S : jam_ring.srs.Srs} {srs : JamCrypto.Ring.Srs}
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
      ∀ st, p.1 = .Ok st → ∀ r ∈ st.2.available.val, Bridge.ReportSorted r ⦄ :=
  WP.spec_mono (Wrapper.import_block_spec_pvm_tr _ _ hSrs h k rp inv chain ancestors hanc s b hfit hsort hs
    hser hxparts hu Bridge.Pvm.memRel (Refines.JamAccumulate.invokeRefinesInv_interp h64)
    Refines.JamPvm.memory_memOK h64 hP hgfit hI hBA hAC) (fun _ hp st hst => (hp.2 st hst).2)

/-- **The headline's lift map is injective on the result.** Under the headline's hypotheses, when the
    Rust `import_block` returns `Ok st`, any `(σ, t)` with `StateInvR σ` and `ReportSorted` reports
    whose image `(stateOf σ, importTrace t)` equals `st`'s is `st`. With
    `Wrapper.import_block_spec_interp`, jam-lean's `importBlockWith` result determines the Rust
    `(σ′, tr)` uniquely among invariant-carrying values. -/
theorem import_block_lift_injective {S : jam_ring.srs.Srs} {srs : JamCrypto.Ring.Srs}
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
      ∀ st, p.1 = .Ok st → ∀ st' : state.State × jam_block.ImportTrace,
        StateInvR st'.1 → (∀ r ∈ st'.2.available.val, Bridge.ReportSorted r) →
        (stateOf st'.1, importTrace st'.2) = (stateOf st.1, importTrace st.2) → st' = st ⦄ :=
  WP.spec_mono (Wrapper.import_block_spec_pvm_tr _ _ hSrs h k rp inv chain ancestors hanc s b hfit hsort hs
    hser hxparts hu Bridge.Pvm.memRel (Refines.JamAccumulate.invokeRefinesInv_interp h64)
    Refines.JamPvm.memory_memOK h64 hP hgfit hI hBA hAC) (fun _ hp st hst st' hs' hr' heq => by
      obtain ⟨hsi, hrs⟩ := hp.2 st hst
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (stateOf_injective hs' hsi heq.1) (importTrace_injective_of_sorted hr' hrs heq.2))

/-! ## The witness

The headline's witness (`Wrapper.import_block_spec_witness`) instantiates every hypothesis but `h64`
at the state `s0` and block `b0`. jam-lean rejects `b0` under the real crypto, so the Rust returns an
error there and the `Ok` branch of both theorems holds vacuously at the witness: the corollaries
below show the hypotheses are satisfiable, not that the `Ok` branch is reached. -/

open Refines.JamBlock.Witness Refines.JamBlock.Wrapper

/-- `import_block_trace_sorted`'s hypotheses are jointly satisfiable (all but `h64`), at the headline's
    witness. The `Ok` branch is vacuous there (jam-lean rejects `b0`). -/
theorem import_block_trace_sorted_witness (h64 : 2 ^ 32 < Usize.max) :
    import.import_block jam_accumulate.invoke.Interp.Insts.Jam_accumulateInvokeInvokeMemory
        jam_pvm.memory.Memory.Insts.Jam_pvmMemMem rpTiny ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩
        ⟨⟩ ⟨⟩ () anc0 s0 b0 ⦃ p =>
      ∀ st, p.1 = .Ok st → ∀ r ∈ st.2.available.val, Bridge.ReportSorted r ⦄ := by
  have hP : Refines.JamBlock.ParamsOK (Work.paramsOf rpTiny) := by
    rw [paramsOf_rpTiny]; exact Refines.JamBlock.paramsOK_tiny
  have hI : Spec.StateInv.StateInv (Work.paramsOf rpTiny) (stateOf s0) := by
    rw [paramsOf_rpTiny]; exact witness_hI
  exact import_block_trace_sorted Refines.JamRing.srsRepr_empty ⟨⟩ ⟨⟩ rpTiny () chain0 anc0 witness_hanc
    s0 b0 witness_hfit witness_hsort witness_hs witness_hser witness_hxparts witness_hu h64 hP
    (fun g hg => (witness_hall g hg).2) hI (by rw [paramsOf_rpTiny]; exact witness_hBA _ chain0)
    (by rw [paramsOf_rpTiny]; exact witness_hAC _ chain0)

/-- `import_block_lift_injective`'s hypotheses are jointly satisfiable (all but `h64`), at the
    headline's witness. The `Ok` branch is vacuous there (jam-lean rejects `b0`). -/
theorem import_block_lift_injective_witness (h64 : 2 ^ 32 < Usize.max) :
    import.import_block jam_accumulate.invoke.Interp.Insts.Jam_accumulateInvokeInvokeMemory
        jam_pvm.memory.Memory.Insts.Jam_pvmMemMem rpTiny ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩
        ⟨⟩ ⟨⟩ () anc0 s0 b0 ⦃ p =>
      ∀ st, p.1 = .Ok st → ∀ st' : state.State × jam_block.ImportTrace,
        StateInvR st'.1 → (∀ r ∈ st'.2.available.val, Bridge.ReportSorted r) →
        (stateOf st'.1, importTrace st'.2) = (stateOf st.1, importTrace st.2) → st' = st ⦄ := by
  have hP : Refines.JamBlock.ParamsOK (Work.paramsOf rpTiny) := by
    rw [paramsOf_rpTiny]; exact Refines.JamBlock.paramsOK_tiny
  have hI : Spec.StateInv.StateInv (Work.paramsOf rpTiny) (stateOf s0) := by
    rw [paramsOf_rpTiny]; exact witness_hI
  exact import_block_lift_injective Refines.JamRing.srsRepr_empty ⟨⟩ ⟨⟩ rpTiny () chain0 anc0 witness_hanc
    s0 b0 witness_hfit witness_hsort witness_hs witness_hser witness_hxparts witness_hu h64 hP
    (fun g hg => (witness_hall g hg).2) hI (by rw [paramsOf_rpTiny]; exact witness_hBA _ chain0)
    (by rw [paramsOf_rpTiny]; exact witness_hAC _ chain0)

end Refines.JamBlock.TraceSorted
