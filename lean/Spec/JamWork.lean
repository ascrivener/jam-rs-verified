import JAM.Work
import JAM.Params

/-! # Characterisations of jam-lean's accumulation work types (GP v0.8.1 §12, Appendix C)

The refinement proofs in `Refines/JamWork.lean` use only the lemmas here, never jam-lean's
definitions directly. -/

namespace Spec.Work

open JAM Codec

/-- $\mathcal{E}$ of the parameters as `fetch` case 0 returns them, in four groups. -/
theorem params_encode_eq (c : Params) :
    c.encode =
      (fixed 8 c.itemDeposit ++ fixed 8 c.byteDeposit ++ fixed 8 c.baseDeposit ++ fixed 2 c.coreCount ++
        fixed 4 c.expungePeriod ++ fixed 4 c.epochLen) ++
      (fixed 8 c.reportAccGas ++ fixed 8 c.packageAuthGas ++ fixed 8 c.packageRefGas ++
        fixed 8 c.blockAccGas) ++
      (fixed 2 c.recentHistoryLen ++ fixed 2 c.maxPackageItems ++ fixed 2 c.maxReportDeps ++
        fixed 2 c.maxBlockTickets ++ fixed 4 c.maxLookupAnchorAge ++ fixed 2 c.authPoolSize ++
        fixed 2 c.slotSeconds ++ fixed 2 c.authQueueSize ++ fixed 2 c.rotationPeriod ++
        fixed 2 c.maxPackageXts ++ fixed 2 c.assuranceTimeout) ++
      (fixed 4 c.maxAuthCodeSize ++ fixed 4 c.maxInputSize ++ fixed 4 c.maxServiceCodeSize ++
        fixed 4 c.maxPackageImports ++ fixed 4 c.maxReportVarSize ++ fixed 4 c.memoSize ++
        fixed 4 c.maxPackageExports ++ fixed 4 c.epochTailStart) := by
  unfold Params.encode; simp only [List.append_assoc]

/-- $\mathcal{E}(o \in \mathbb{U}) = \mathcal{E}(0, p, e, a, y, g, O(\mathbf{l}), \updownarrow \mathbf{t})$. -/
theorem operand_encode_eq (o : OperandTuple) :
    o.encode = nat 0 ++ blob o.packageHash ++ blob o.segmentRoot ++ blob o.authorizer ++
      blob o.payloadHash ++ nat o.gasLimit ++ o.result.encode ++ var o.authTrace := rfl

/-- $\mathcal{E}(x \in \defxfer) = \mathcal{E}(1, \mathcal{E}_4(s), \mathcal{E}_4(d), x_u, \mathcal{E}_8(a), m, \mathcal{E}_8(g))$. -/
theorem transfer_encode_eq (x : DeferredTransfer) :
    x.encode = nat 1 ++ fixed 4 x.source ++ fixed 4 x.dest ++ nat (if x.destSupervisor then 1 else 0) ++
      fixed 8 x.amount ++ blob x.memo ++ fixed 8 x.gas := rfl

theorem input_encode_operand (o : OperandTuple) : (AccumulateInput.operand o).encode = o.encode := rfl
theorem input_encode_transfer (x : DeferredTransfer) :
    (AccumulateInput.transfer x).encode = x.encode := rfl

end Spec.Work
