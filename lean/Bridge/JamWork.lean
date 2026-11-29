import Generated.JamWork.Funs
import Bridge.JamCodec
import Spec.JamWork
import JAM.Accumulation

/-! # The Rust accumulation work types read as jam-lean's

Every bridge here is logic-free (field by field, or constructor by constructor), lossless, and
proved injective (CLAUDE.md, "Bridges are part of the claim"). Integers read as their `Nat` values,
hashes and octet strings as `ByteArray`s (`Bridge.ablob`, `Bridge.vblob`), work results through
jam-codec's `Bridge.workResult`. -/

open Aeneas Aeneas.Std

namespace Bridge.Work

open jam_work Bridge

/-- The chain parameters, field by field. -/
def paramsOf (p : Params) : JAM.Params where
  itemDeposit := p.item_deposit.val
  byteDeposit := p.byte_deposit.val
  baseDeposit := p.base_deposit.val
  coreCount := p.core_count.val
  expungePeriod := p.expunge_period.val
  epochLen := p.epoch_len.val
  reportAccGas := p.report_acc_gas.val
  packageAuthGas := p.package_auth_gas.val
  packageRefGas := p.package_ref_gas.val
  blockAccGas := p.block_acc_gas.val
  recentHistoryLen := p.recent_history_len.val
  maxPackageItems := p.max_package_items.val
  maxReportDeps := p.max_report_deps.val
  maxBlockTickets := p.max_block_tickets.val
  maxLookupAnchorAge := p.max_lookup_anchor_age.val
  authPoolSize := p.auth_pool_size.val
  slotSeconds := p.slot_seconds.val
  authQueueSize := p.auth_queue_size.val
  rotationPeriod := p.rotation_period.val
  maxPackageXts := p.max_package_xts.val
  assuranceTimeout := p.assurance_timeout.val
  maxAuthCodeSize := p.max_auth_code_size.val
  maxInputSize := p.max_input_size.val
  maxServiceCodeSize := p.max_service_code_size.val
  maxPackageImports := p.max_package_imports.val
  maxReportVarSize := p.max_report_var_size.val
  memoSize := p.memo_size.val
  maxPackageExports := p.max_package_exports.val
  epochTailStart := p.epoch_tail_start.val

theorem paramsOf_injective : Function.Injective paramsOf := by
  intro a b h
  cases a; cases b
  simp only [paramsOf, JAM.Params.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, h22, h23, h24, h25, h26, h27, h28, h29⟩ := h
  simp only [Params.mk.injEq]
  exact ⟨scalar_val_injective h1, scalar_val_injective h2, scalar_val_injective h3,
    scalar_val_injective h4, scalar_val_injective h5, scalar_val_injective h6,
    scalar_val_injective h7, scalar_val_injective h8, scalar_val_injective h9,
    scalar_val_injective h10, scalar_val_injective h11, scalar_val_injective h12,
    scalar_val_injective h13, scalar_val_injective h14, scalar_val_injective h15,
    scalar_val_injective h16, scalar_val_injective h17, scalar_val_injective h18,
    scalar_val_injective h19, scalar_val_injective h20, scalar_val_injective h21,
    scalar_val_injective h22, scalar_val_injective h23, scalar_val_injective h24,
    scalar_val_injective h25, scalar_val_injective h26, scalar_val_injective h27,
    scalar_val_injective h28, scalar_val_injective h29⟩

/-- An operand tuple, field by field. -/
def operandOf (o : OperandTuple) : JAM.OperandTuple where
  packageHash := ablob o.package_hash
  segmentRoot := ablob o.segment_root
  authorizer := ablob o.authorizer
  payloadHash := ablob o.payload_hash
  gasLimit := o.gas_limit.val
  authTrace := vblob o.auth_trace
  result := workResult o.result

theorem operandOf_injective : Function.Injective operandOf := by
  intro a b h
  cases a; cases b
  simp only [operandOf, JAM.OperandTuple.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  simp only [OperandTuple.mk.injEq]
  exact ⟨ablob_injective h1, ablob_injective h2, ablob_injective h3, ablob_injective h4,
    scalar_val_injective h5, vblob_injective h6, workResult_injective h7⟩

/-- A deferred transfer, field by field. -/
def transferOf (x : DeferredTransfer) : JAM.DeferredTransfer where
  source := x.source.val
  dest := x.dest.val
  destSupervisor := x.dest_supervisor
  amount := x.amount.val
  memo := vblob x.memo
  gas := x.gas.val

theorem transferOf_injective : Function.Injective transferOf := by
  intro a b h
  cases a; cases b
  simp only [transferOf, JAM.DeferredTransfer.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [DeferredTransfer.mk.injEq]
  exact ⟨scalar_val_injective h1, scalar_val_injective h2, h3, scalar_val_injective h4,
    vblob_injective h5, scalar_val_injective h6⟩

/-- An accumulation input, constructor by constructor. -/
def inputOf : AccumulateInput → JAM.AccumulateInput
  | .Operand o => .operand (operandOf o)
  | .Transfer x => .transfer (transferOf x)

theorem inputOf_injective : Function.Injective inputOf := by
  intro a b h
  cases a <;> cases b <;> simp only [inputOf, reduceCtorEq, JAM.AccumulateInput.operand.injEq,
    JAM.AccumulateInput.transfer.injEq] at h
  · rw [operandOf_injective h]
  · rw [transferOf_injective h]

/-- One service's accumulation statistics, as jam-lean's `Nat × AccStat`. -/
def accStatOf (s : AccStat) : Nat × JAM.AccStat :=
  (s.service.val, (s.count.val, s.transfers.val, s.gas.val))

theorem accStatOf_injective : Function.Injective accStatOf := by
  intro a b h
  cases a; cases b
  simp only [accStatOf, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [AccStat.mk.injEq]
  exact ⟨scalar_val_injective h1, scalar_val_injective h2, scalar_val_injective h3,
    scalar_val_injective h4⟩

end Bridge.Work
