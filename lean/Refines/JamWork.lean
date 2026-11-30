import Generated.JamWork.Funs
import Bridge.JamWork
import Spec.JamWork
import Refines.JamCodec

/-! # The Rust accumulation work types' encoders refine jam-lean's (GP v0.8.1 Appendix C)

The proofs use jam-lean only through `Spec/JamWork.lean` (and jam-codec's `Spec/JamCodec.lean`).
Each theorem states that an encoder of `crates/jam-work` returns without panicking and appends
exactly jam-lean's encoding of the bridged value. The only hypothesis is that the output fits
(`usize::MAX`), as for jam-codec's encoders. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamWork

open jam_work Bridge Bridge.Work Refines.JamCodec

theorem u32_cast64 (x : U32) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have := x.hBounds; simp [UScalarTy.numBits] at *; omega)

theorem bytes_len (v : alloc.vec.Vec U8) : (bytes v).length = v.val.length := by simp [bytes_def]

theorem encode_deposits_spec (p : Params) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + 34 ≤ Usize.max) :
    Params.encode_deposits p out ⦃ r => bytes r = bytes out ++ (JAM.Codec.fixed 8 p.item_deposit.val ++ JAM.Codec.fixed 8 p.byte_deposit.val ++ JAM.Codec.fixed 8 p.base_deposit.val ++ JAM.Codec.fixed 2 p.core_count.val ++ JAM.Codec.fixed 4 p.expunge_period.val ++ JAM.Codec.fixed 4 p.epoch_len.val) ⦄ := by
  unfold Params.encode_deposits
  step with encode_fixed_spec as ⟨o0, h0⟩
  have l0 := bytes_length_of h0; rw [Spec.Codec.length_fixed] at l0
  step with encode_fixed_spec as ⟨o1, h1⟩
  have l1 := bytes_length_of h1; rw [Spec.Codec.length_fixed] at l1
  step with encode_fixed_spec as ⟨o2, h2⟩
  have l2 := bytes_length_of h2; rw [Spec.Codec.length_fixed] at l2
  step as ⟨c3, hc3⟩
  step with encode_fixed_spec as ⟨o3, h3⟩
  have l3 := bytes_length_of h3; rw [Spec.Codec.length_fixed] at l3
  step as ⟨c4, hc4⟩
  step with encode_fixed_spec as ⟨o4, h4⟩
  have l4 := bytes_length_of h4; rw [Spec.Codec.length_fixed] at l4
  step as ⟨c5, hc5⟩
  step with encode_fixed_spec as ⟨o5, h5⟩
  have l5 := bytes_length_of h5; rw [Spec.Codec.length_fixed] at l5
  rw [h5, h4, h3, h2, h1, h0]
  simp only [hc3, hc4, hc5, u32_cast64, List.append_assoc]

theorem encode_gas_spec (p : Params) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + 32 ≤ Usize.max) :
    Params.encode_gas p out ⦃ r => bytes r = bytes out ++ (JAM.Codec.fixed 8 p.report_acc_gas.val ++ JAM.Codec.fixed 8 p.package_auth_gas.val ++ JAM.Codec.fixed 8 p.package_ref_gas.val ++ JAM.Codec.fixed 8 p.block_acc_gas.val) ⦄ := by
  unfold Params.encode_gas
  step with encode_fixed_spec as ⟨o0, h0⟩
  have l0 := bytes_length_of h0; rw [Spec.Codec.length_fixed] at l0
  step with encode_fixed_spec as ⟨o1, h1⟩
  have l1 := bytes_length_of h1; rw [Spec.Codec.length_fixed] at l1
  step with encode_fixed_spec as ⟨o2, h2⟩
  have l2 := bytes_length_of h2; rw [Spec.Codec.length_fixed] at l2
  step with encode_fixed_spec as ⟨o3, h3⟩
  have l3 := bytes_length_of h3; rw [Spec.Codec.length_fixed] at l3
  rw [h3, h2, h1, h0]
  simp only [u32_cast64, List.append_assoc]

theorem encode_limits_spec (p : Params) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + 24 ≤ Usize.max) :
    Params.encode_limits p out ⦃ r => bytes r = bytes out ++ (JAM.Codec.fixed 2 p.recent_history_len.val ++ JAM.Codec.fixed 2 p.max_package_items.val ++ JAM.Codec.fixed 2 p.max_report_deps.val ++ JAM.Codec.fixed 2 p.max_block_tickets.val ++ JAM.Codec.fixed 4 p.max_lookup_anchor_age.val ++ JAM.Codec.fixed 2 p.auth_pool_size.val ++ JAM.Codec.fixed 2 p.slot_seconds.val ++ JAM.Codec.fixed 2 p.auth_queue_size.val ++ JAM.Codec.fixed 2 p.rotation_period.val ++ JAM.Codec.fixed 2 p.max_package_xts.val ++ JAM.Codec.fixed 2 p.assurance_timeout.val) ⦄ := by
  unfold Params.encode_limits
  step as ⟨c0, hc0⟩
  step with encode_fixed_spec as ⟨o0, h0⟩
  have l0 := bytes_length_of h0; rw [Spec.Codec.length_fixed] at l0
  step as ⟨c1, hc1⟩
  step with encode_fixed_spec as ⟨o1, h1⟩
  have l1 := bytes_length_of h1; rw [Spec.Codec.length_fixed] at l1
  step as ⟨c2, hc2⟩
  step with encode_fixed_spec as ⟨o2, h2⟩
  have l2 := bytes_length_of h2; rw [Spec.Codec.length_fixed] at l2
  step as ⟨c3, hc3⟩
  step with encode_fixed_spec as ⟨o3, h3⟩
  have l3 := bytes_length_of h3; rw [Spec.Codec.length_fixed] at l3
  step as ⟨c4, hc4⟩
  step with encode_fixed_spec as ⟨o4, h4⟩
  have l4 := bytes_length_of h4; rw [Spec.Codec.length_fixed] at l4
  step as ⟨c5, hc5⟩
  step with encode_fixed_spec as ⟨o5, h5⟩
  have l5 := bytes_length_of h5; rw [Spec.Codec.length_fixed] at l5
  step as ⟨c6, hc6⟩
  step with encode_fixed_spec as ⟨o6, h6⟩
  have l6 := bytes_length_of h6; rw [Spec.Codec.length_fixed] at l6
  step as ⟨c7, hc7⟩
  step with encode_fixed_spec as ⟨o7, h7⟩
  have l7 := bytes_length_of h7; rw [Spec.Codec.length_fixed] at l7
  step as ⟨c8, hc8⟩
  step with encode_fixed_spec as ⟨o8, h8⟩
  have l8 := bytes_length_of h8; rw [Spec.Codec.length_fixed] at l8
  step as ⟨c9, hc9⟩
  step with encode_fixed_spec as ⟨o9, h9⟩
  have l9 := bytes_length_of h9; rw [Spec.Codec.length_fixed] at l9
  step as ⟨c10, hc10⟩
  step with encode_fixed_spec as ⟨o10, h10⟩
  have l10 := bytes_length_of h10; rw [Spec.Codec.length_fixed] at l10
  rw [h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]
  simp only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, u32_cast64, List.append_assoc]

theorem encode_sizes_spec (p : Params) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + 32 ≤ Usize.max) :
    Params.encode_sizes p out ⦃ r => bytes r = bytes out ++ (JAM.Codec.fixed 4 p.max_auth_code_size.val ++ JAM.Codec.fixed 4 p.max_input_size.val ++ JAM.Codec.fixed 4 p.max_service_code_size.val ++ JAM.Codec.fixed 4 p.max_package_imports.val ++ JAM.Codec.fixed 4 p.max_report_var_size.val ++ JAM.Codec.fixed 4 p.memo_size.val ++ JAM.Codec.fixed 4 p.max_package_exports.val ++ JAM.Codec.fixed 4 p.epoch_tail_start.val) ⦄ := by
  unfold Params.encode_sizes
  step as ⟨c0, hc0⟩
  step with encode_fixed_spec as ⟨o0, h0⟩
  have l0 := bytes_length_of h0; rw [Spec.Codec.length_fixed] at l0
  step as ⟨c1, hc1⟩
  step with encode_fixed_spec as ⟨o1, h1⟩
  have l1 := bytes_length_of h1; rw [Spec.Codec.length_fixed] at l1
  step as ⟨c2, hc2⟩
  step with encode_fixed_spec as ⟨o2, h2⟩
  have l2 := bytes_length_of h2; rw [Spec.Codec.length_fixed] at l2
  step as ⟨c3, hc3⟩
  step with encode_fixed_spec as ⟨o3, h3⟩
  have l3 := bytes_length_of h3; rw [Spec.Codec.length_fixed] at l3
  step as ⟨c4, hc4⟩
  step with encode_fixed_spec as ⟨o4, h4⟩
  have l4 := bytes_length_of h4; rw [Spec.Codec.length_fixed] at l4
  step as ⟨c5, hc5⟩
  step with encode_fixed_spec as ⟨o5, h5⟩
  have l5 := bytes_length_of h5; rw [Spec.Codec.length_fixed] at l5
  step as ⟨c6, hc6⟩
  step with encode_fixed_spec as ⟨o6, h6⟩
  have l6 := bytes_length_of h6; rw [Spec.Codec.length_fixed] at l6
  step as ⟨c7, hc7⟩
  step with encode_fixed_spec as ⟨o7, h7⟩
  have l7 := bytes_length_of h7; rw [Spec.Codec.length_fixed] at l7
  rw [h7, h6, h5, h4, h3, h2, h1, h0]
  simp only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, u32_cast64, List.append_assoc]

/-- $\mathcal{E}$ of the parameters as `fetch` case 0 returns them (122 octets). -/
theorem params_encode_spec (p : Params) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + 122 ≤ Usize.max) :
    Params.encode p out ⦃ r => bytes r = bytes out ++ (paramsOf p).encode ⦄ := by
  unfold Params.encode
  step with encode_deposits_spec p out (by omega) as ⟨o1, h1⟩
  have l1 := bytes_length_of h1
  step with encode_gas_spec p o1 (by simp [Spec.Codec.length_fixed] at l1; omega) as ⟨o2, h2⟩
  have l2 := bytes_length_of h2
  step with encode_limits_spec p o2 (by simp [Spec.Codec.length_fixed] at l1 l2; omega) as ⟨o3, h3⟩
  have l3 := bytes_length_of h3
  step with encode_sizes_spec p o3 (by simp [Spec.Codec.length_fixed] at l1 l2 l3; omega) as ⟨o4, h4⟩
  rw [h4, h3, h2, h1, Spec.Work.params_encode_eq]
  simp only [paramsOf, List.append_assoc]

theorem blob_deref (v : alloc.vec.Vec U8) : blob (alloc.vec.Vec.deref v) = vblob v := by
  simp [blob, vblob, alloc.vec.Vec.deref, sbytes, bytes]

/-- The `OperandTuple` instance of `Encode` refines jam-lean's `OperandTuple.encode`. -/
theorem operand_encode_refines :
    EncodeRefines OperandTuple.Insts.Jam_codecEncode (fun o => (operandOf o).encode) := by
  intro o out hlen
  simp only [OperandTuple.Insts.Jam_codecEncode, OperandTuple.Insts.Jam_codecEncode.encode]
  simp only [operandOf, Spec.Work.operand_encode_eq, List.length_append, blob_ablob_length] at hlen ⊢
  have h1 := encode_nat_spec_fit 0#u64 out (by simpa using (by omega : out.val.length +
    (JAM.Codec.nat 0).length ≤ Usize.max))
  step with h1 as ⟨o1, p1⟩
  have l1 := bytes_length_of p1
  step with encode_hash_spec as ⟨o2, p2⟩
  have l2 := bytes_length_of p2; rw [blob_ablob_length] at l2
  step with encode_hash_spec as ⟨o3, p3⟩
  have l3 := bytes_length_of p3; rw [blob_ablob_length] at l3
  step with encode_hash_spec as ⟨o4, p4⟩
  have l4 := bytes_length_of p4; rw [blob_ablob_length] at l4
  step with encode_hash_spec as ⟨o5, p5⟩
  have l5 := bytes_length_of p5; rw [blob_ablob_length] at l5
  have h6 := encode_nat_spec_fit o.gas_limit o5 (by omega)
  step with h6 as ⟨o6, p6⟩
  have l6 := bytes_length_of p6
  have h7 := workResult_encode_refines o.result o6
    (by show _ + ((workResult o.result).encode).length ≤ _; omega)
  step with h7 as ⟨o7, p7⟩
  have l7 := bytes_length_of p7
  have h8 := encode_var_spec_fit (alloc.vec.Vec.deref o.auth_trace) o7 (by rw [blob_deref]; omega)
  step with h8 as ⟨o8, p8⟩
  rw [p8, p7, p6, p5, p4, p3, p2, p1, blob_deref]
  simp only [List.append_assoc]

/-- The `DeferredTransfer` instance of `Encode` refines jam-lean's `DeferredTransfer.encode`. -/
theorem transfer_encode_refines :
    EncodeRefines DeferredTransfer.Insts.Jam_codecEncode (fun x => (transferOf x).encode) := by
  intro x out hlen
  simp only [DeferredTransfer.Insts.Jam_codecEncode, DeferredTransfer.Insts.Jam_codecEncode.encode]
  simp only [transferOf, Spec.Work.transfer_encode_eq, List.length_append, Spec.Codec.length_fixed,
    Spec.Codec.blob_eq] at hlen ⊢
  have h1 := encode_nat_spec_fit 1#u64 out (by simpa using (by omega : out.val.length +
    (JAM.Codec.nat 1).length ≤ Usize.max))
  step with h1 as ⟨o1, p1⟩
  have l1 := bytes_length_of p1
  step as ⟨c1, hc1⟩
  step with encode_fixed_spec as ⟨o2, p2⟩
  have l2 := bytes_length_of p2; rw [Spec.Codec.length_fixed] at l2
  step as ⟨c2, hc2⟩
  step with encode_fixed_spec as ⟨o3, p3⟩
  have l3 := bytes_length_of p3; rw [Spec.Codec.length_fixed] at l3
  have hu : ∀ b : Bool, (if b then 1 else 0 : Nat) = (if b then (1#u64 : U64) else 0#u64).val := by
    intro b; cases b <;> rfl
  cases hb : x.dest_supervisor
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok, hb] at hlen ⊢
  · have h4 := encode_nat_spec_fit 0#u64 o3 (by simp at hlen ⊢; omega)
    step with h4 as ⟨o4, p4⟩
    have l4 := bytes_length_of p4
    step with encode_fixed_spec as ⟨o5, p5⟩
    have l5 := bytes_length_of p5; rw [Spec.Codec.length_fixed] at l5
    step with extend_from_slice_u8_spec as ⟨o6, p6⟩
    · simp [alloc.vec.Vec.deref]; simp at hlen l4; omega
    have l6 : o6.val.length = o5.val.length + x.memo.val.length := by
      rw [p6]; simp [alloc.vec.Vec.deref]
    step with encode_fixed_spec as ⟨o7, p7⟩
    · simp at hlen l4 ⊢; omega
    have e6 : bytes o6 = bytes o5 ++ (vblob x.memo).toList := by
      simp [bytes, p6, vblob, alloc.vec.Vec.deref]
    rw [p7, e6, p5, p4, p3, p2, p1, hc1, hc2, u32_cast64, u32_cast64]
    simp only [List.append_assoc]
  · have h4 := encode_nat_spec_fit 1#u64 o3 (by simp at hlen ⊢; omega)
    step with h4 as ⟨o4, p4⟩
    have l4 := bytes_length_of p4
    step with encode_fixed_spec as ⟨o5, p5⟩
    have l5 := bytes_length_of p5; rw [Spec.Codec.length_fixed] at l5
    step with extend_from_slice_u8_spec as ⟨o6, p6⟩
    · simp [alloc.vec.Vec.deref]; simp at hlen l4; omega
    have l6 : o6.val.length = o5.val.length + x.memo.val.length := by
      rw [p6]; simp [alloc.vec.Vec.deref]
    step with encode_fixed_spec as ⟨o7, p7⟩
    · simp at hlen l4 ⊢; omega
    have e6 : bytes o6 = bytes o5 ++ (vblob x.memo).toList := by
      simp [bytes, p6, vblob, alloc.vec.Vec.deref]
    rw [p7, e6, p5, p4, p3, p2, p1, hc1, hc2, u32_cast64, u32_cast64]
    simp only [List.append_assoc]

/-- The `AccumulateInput` instance of `Encode` refines jam-lean's `AccumulateInput.encode`. -/
theorem input_encode_refines :
    EncodeRefines AccumulateInput.Insts.Jam_codecEncode (fun i => (inputOf i).encode) := by
  intro i out hlen
  simp only [AccumulateInput.Insts.Jam_codecEncode, AccumulateInput.Insts.Jam_codecEncode.encode]
  cases i with
  | Operand o =>
    simp only [inputOf, Spec.Work.input_encode_operand] at hlen ⊢
    exact operand_encode_refines o out hlen
  | Transfer x =>
    simp only [inputOf, Spec.Work.input_encode_transfer] at hlen ⊢
    exact transfer_encode_refines x out hlen

end Refines.JamWork
