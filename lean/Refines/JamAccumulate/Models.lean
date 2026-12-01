import Refines.JamAccumulate.Seq
import Refines.JamAccumulate.InvokeInv
import Refines.JamPvm.Mem
import Refines.JamHash.Blake2b

/-! # Witnesses for the outer accumulation's parameter hypotheses

`psi_a_spec`, `acc_one_spec`, `acc_par_spec` and `acc_seq_spec` take the invoker, memory and hasher as
parameters with hypotheses `InvokeRefinesInv`, `MemOK` and `HashRefines`. These corollaries apply each
theorem at the interpreter (`invokeRefinesInv_interp`), the page memory (`memory_memOK`) and the model
hasher (`hashRefines_model`), so the parameter hypotheses are visibly satisfiable. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamAccumulate.Models

open jam_accumulate Bridge Bridge.Account Bridge.JamCollections Bridge.Acc Bridge.Work Bridge.Pvm
  Refines.JamPvm Refines.JamAccumulate Refines.JamCollections Refines.JamAccumulate.PsiA
  Refines.JamAccumulate.Delta Refines.JamAccumulate.Seq

/-- `psi_a_spec` at the interpreter, the page memory and the model hasher. -/
theorem psi_a_model (h64 : 2 ^ 32 < Usize.max) (inv : _) (params : jam_work.Params)
    (entropy : Std.Array U8 32#usize) (e : ctx.PartialState) (slot s : U32) (g : U64)
    (inputs : alloc.vec.Vec jam_work.AccumulateInput) (he : StateInv e)
    (hfit : ∀ a, (accountsOf e.accounts).get? s.val = some a →
      Spec.Acc.BalanceBound (Spec.Acc.creditedState (partialStateOf e) s.val a (inputs.val.map inputOf)).accounts)
    (henv : (JAM.Codec.varSeq JAM.AccumulateInput.encode (inputs.val.map inputOf)).length ≤ Usize.max)
    (hcap : ∀ k a, (accountsOf e.accounts).get? k = some a → a.entries.size + g.val / 2193 < 2 ^ 64 - 1) :
    psi_a.psi_a invoke.Interp.Insts.Jam_accumulateInvokeInvokeMemory jam_pvm.memory.Memory.Insts.Jam_pvmMemMem
        Refines.JamAccount.modelHasher inv params entropy e slot s g inputs ⦃ r =>
      accOutOf r.1 = JAM.psiA (paramsOf params) (octets32 entropy) (partialStateOf e) slot.val s.val
        g.val (inputs.val.map inputOf) ∧ AccOutInv r.1 ⦄ :=
  psi_a_spec _ _ _ memRel (invokeRefinesInv_interp h64) memory_memOK hashRefines_model h64 inv params entropy
    e slot s g inputs he hfit henv hcap


/-- `psi_a_model` with the proved `jam_hash::Blake2b` in place of jam-lean's Blake2b: the
    Blake2b-256 hypothesis is discharged by `Refines.JamHash.Blake2b.blake2b_hashRefines`. -/
theorem psi_a_blake2b (h64 : 2 ^ 32 < Usize.max) (inv : _) (params : jam_work.Params)
    (entropy : Std.Array U8 32#usize) (e : ctx.PartialState) (slot s : U32) (g : U64)
    (inputs : alloc.vec.Vec jam_work.AccumulateInput) (he : StateInv e)
    (hfit : ∀ a, (accountsOf e.accounts).get? s.val = some a →
      Spec.Acc.BalanceBound (Spec.Acc.creditedState (partialStateOf e) s.val a (inputs.val.map inputOf)).accounts)
    (henv : (JAM.Codec.varSeq JAM.AccumulateInput.encode (inputs.val.map inputOf)).length ≤ Usize.max)
    (hcap : ∀ k a, (accountsOf e.accounts).get? k = some a → a.entries.size + g.val / 2193 < 2 ^ 64 - 1) :
    psi_a.psi_a invoke.Interp.Insts.Jam_accumulateInvokeInvokeMemory jam_pvm.memory.Memory.Insts.Jam_pvmMemMem
        jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256 inv params entropy e slot s g inputs ⦃ r =>
      accOutOf r.1 = JAM.psiA (paramsOf params) (octets32 entropy) (partialStateOf e) slot.val s.val
        g.val (inputs.val.map inputOf) ∧ AccOutInv r.1 ⦄ :=
  psi_a_spec _ _ _ memRel (invokeRefinesInv_interp h64) memory_memOK Refines.JamHash.Blake2b.blake2b_hashRefines h64 inv params entropy
    e slot s g inputs he hfit henv hcap
/-- `acc_one_spec` at the interpreter, the page memory and the model hasher. -/
theorem acc_one_model (h64 : 2 ^ 32 < Usize.max) (inv : _) (params : jam_work.Params)
    (entropy : Std.Array U8 32#usize) (slot : U32) (e : ctx.PartialState) (t : Slice jam_work.DeferredTransfer)
    (r : Slice jam_codec.WorkReport) (f : jam_collections.SortedMap U32 U64) (s : U32)
    (he : StateInv e) (hf : MapInv u32Nat f) (hlen : t.length + digestCount r.val ≤ Usize.max)
    (hfit : ∀ a, (accountsOf e.accounts).get? s.val = some a →
      Spec.Acc.BalanceBound (Spec.Acc.creditedState (partialStateOf e) s.val a
        (Spec.Acc.accInputs (t.val.map transferOf) (r.val.map workReport) s.val)).accounts)
    (henv : (JAM.Codec.varSeq JAM.AccumulateInput.encode
      (Spec.Acc.accInputs (t.val.map transferOf) (r.val.map workReport) s.val)).length ≤ Usize.max)
    (hcap : ∀ k a, (accountsOf e.accounts).get? k = some a →
      a.entries.size + min (Spec.Acc.accGas (t.val.map transferOf) (r.val.map workReport)
        (sortedMap u32Nat (·.val) f) s.val) (2 ^ 64 - 1) / 2193 < 2 ^ 64 - 1) :
    psi_a.acc_one invoke.Interp.Insts.Jam_accumulateInvokeInvokeMemory jam_pvm.memory.Memory.Insts.Jam_pvmMemMem
        Refines.JamAccount.modelHasher inv params entropy slot e t r f s ⦃ x =>
      accOutOf x.1 = JAM.accOne (paramsOf params) (octets32 entropy) slot.val (partialStateOf e)
        (t.val.map transferOf) (r.val.map workReport) (sortedMap u32Nat (·.val) f) s.val ∧
      AccOutInv x.1 ⦄ :=
  acc_one_spec _ _ _ memRel (invokeRefinesInv_interp h64) memory_memOK hashRefines_model h64 inv params entropy
    slot e t r f s he hf hlen hfit henv hcap


/-- `acc_one_model` with the proved `jam_hash::Blake2b` in place of jam-lean's Blake2b: the
    Blake2b-256 hypothesis is discharged by `Refines.JamHash.Blake2b.blake2b_hashRefines`. -/
theorem acc_one_blake2b (h64 : 2 ^ 32 < Usize.max) (inv : _) (params : jam_work.Params)
    (entropy : Std.Array U8 32#usize) (slot : U32) (e : ctx.PartialState) (t : Slice jam_work.DeferredTransfer)
    (r : Slice jam_codec.WorkReport) (f : jam_collections.SortedMap U32 U64) (s : U32)
    (he : StateInv e) (hf : MapInv u32Nat f) (hlen : t.length + digestCount r.val ≤ Usize.max)
    (hfit : ∀ a, (accountsOf e.accounts).get? s.val = some a →
      Spec.Acc.BalanceBound (Spec.Acc.creditedState (partialStateOf e) s.val a
        (Spec.Acc.accInputs (t.val.map transferOf) (r.val.map workReport) s.val)).accounts)
    (henv : (JAM.Codec.varSeq JAM.AccumulateInput.encode
      (Spec.Acc.accInputs (t.val.map transferOf) (r.val.map workReport) s.val)).length ≤ Usize.max)
    (hcap : ∀ k a, (accountsOf e.accounts).get? k = some a →
      a.entries.size + min (Spec.Acc.accGas (t.val.map transferOf) (r.val.map workReport)
        (sortedMap u32Nat (·.val) f) s.val) (2 ^ 64 - 1) / 2193 < 2 ^ 64 - 1) :
    psi_a.acc_one invoke.Interp.Insts.Jam_accumulateInvokeInvokeMemory jam_pvm.memory.Memory.Insts.Jam_pvmMemMem
        jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256 inv params entropy slot e t r f s ⦃ x =>
      accOutOf x.1 = JAM.accOne (paramsOf params) (octets32 entropy) slot.val (partialStateOf e)
        (t.val.map transferOf) (r.val.map workReport) (sortedMap u32Nat (·.val) f) s.val ∧
      AccOutInv x.1 ⦄ :=
  acc_one_spec _ _ _ memRel (invokeRefinesInv_interp h64) memory_memOK Refines.JamHash.Blake2b.blake2b_hashRefines h64 inv params entropy
    slot e t r f s he hf hlen hfit henv hcap
/-- `acc_par_spec` at the interpreter, the page memory and the model hasher. -/
theorem acc_par_model (h64 : 2 ^ 32 < Usize.max) (inv : _) (params : jam_work.Params)
    (entropy : Std.Array U8 32#usize) (slot : U32) (e : ctx.PartialState) (t : Slice jam_work.DeferredTransfer)
    (r : Slice jam_codec.WorkReport) (f : jam_collections.SortedMap U32 U64) (he : StateInv e)
    (hf : MapInv u32Nat f) (hsup : Spec.Acc.supply (accountsOf e.accounts) (t.val.map transferOf) < 2 ^ 64)
    (hround : RoundOK (paramsOf params) (octets32 entropy) slot.val (partialStateOf e) (t.val.map transferOf)
      (r.val.map workReport) (sortedMap u32Nat (·.val) f)) :
    delta.acc_par invoke.Interp.Insts.Jam_accumulateInvokeInvokeMemory jam_pvm.memory.Memory.Insts.Jam_pvmMemMem
        Refines.JamAccount.modelHasher inv params entropy slot e t r f ⦃ x =>
      match x.1 with
      | .Ok (e', t', b, u) =>
        JAM.accPar (paramsOf params) (octets32 entropy) slot.val (partialStateOf e) (t.val.map transferOf)
            (r.val.map workReport) (sortedMap u32Nat (·.val) f) =
          .ok (partialStateOf e', t'.val.map transferOf, b.val.map outputOf, u.val.map gasUseOf) ∧
        StateInv e'
      | .Err err =>
        JAM.accPar (paramsOf params) (octets32 entropy) slot.val (partialStateOf e) (t.val.map transferOf)
            (r.val.map workReport) (sortedMap u32Nat (·.val) f) = .error (accErrorOf err) ⦄ :=
  AccPar.acc_par_spec _ _ _ memRel (invokeRefinesInv_interp h64) memory_memOK hashRefines_model h64 inv params
    entropy slot e t r f he hf hsup hround


/-- `acc_par_model` with the proved `jam_hash::Blake2b` in place of jam-lean's Blake2b: the
    Blake2b-256 hypothesis is discharged by `Refines.JamHash.Blake2b.blake2b_hashRefines`. -/
theorem acc_par_blake2b (h64 : 2 ^ 32 < Usize.max) (inv : _) (params : jam_work.Params)
    (entropy : Std.Array U8 32#usize) (slot : U32) (e : ctx.PartialState) (t : Slice jam_work.DeferredTransfer)
    (r : Slice jam_codec.WorkReport) (f : jam_collections.SortedMap U32 U64) (he : StateInv e)
    (hf : MapInv u32Nat f) (hsup : Spec.Acc.supply (accountsOf e.accounts) (t.val.map transferOf) < 2 ^ 64)
    (hround : RoundOK (paramsOf params) (octets32 entropy) slot.val (partialStateOf e) (t.val.map transferOf)
      (r.val.map workReport) (sortedMap u32Nat (·.val) f)) :
    delta.acc_par invoke.Interp.Insts.Jam_accumulateInvokeInvokeMemory jam_pvm.memory.Memory.Insts.Jam_pvmMemMem
        jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256 inv params entropy slot e t r f ⦃ x =>
      match x.1 with
      | .Ok (e', t', b, u) =>
        JAM.accPar (paramsOf params) (octets32 entropy) slot.val (partialStateOf e) (t.val.map transferOf)
            (r.val.map workReport) (sortedMap u32Nat (·.val) f) =
          .ok (partialStateOf e', t'.val.map transferOf, b.val.map outputOf, u.val.map gasUseOf) ∧
        StateInv e'
      | .Err err =>
        JAM.accPar (paramsOf params) (octets32 entropy) slot.val (partialStateOf e) (t.val.map transferOf)
            (r.val.map workReport) (sortedMap u32Nat (·.val) f) = .error (accErrorOf err) ⦄ :=
  AccPar.acc_par_spec _ _ _ memRel (invokeRefinesInv_interp h64) memory_memOK Refines.JamHash.Blake2b.blake2b_hashRefines h64 inv params
    entropy slot e t r f he hf hsup hround
/-- `acc_seq_spec` at the interpreter, the page memory and the model hasher. -/
theorem acc_seq_model (h64 : 2 ^ 32 < Usize.max) (params : jam_work.Params) (entropy : Std.Array U8 32#usize)
    (slot : U32) (fuel : U128) (inv : _) (g : I128) (t : Slice jam_work.DeferredTransfer)
    (r : Slice jam_codec.WorkReport) (e : ctx.PartialState) (f : jam_collections.SortedMap U32 U64)
    (he : StateInv e) (hf : MapInv u32Nat f)
    (hfits : Spec.Acc.SeqFits (paramsOf params) (octets32 entropy) slot.val fuel.val g.val (t.val.map transferOf)
      (r.val.map workReport) (partialStateOf e) (sortedMap u32Nat (·.val) f))
    (hseq : SeqOK (paramsOf params) (octets32 entropy) slot.val fuel.val g.val (t.val.map transferOf)
      (r.val.map workReport) (partialStateOf e) (sortedMap u32Nat (·.val) f)) :
    seq.acc_seq invoke.Interp.Insts.Jam_accumulateInvokeInvokeMemory jam_pvm.memory.Memory.Insts.Jam_pvmMemMem
        Refines.JamAccount.modelHasher inv params entropy slot fuel g t r e f ⦃ x =>
      match x.1 with
      | .Ok (j, e', b, u, td) =>
        JAM.accSeq (paramsOf params) (octets32 entropy) slot.val fuel.val g.val (t.val.map transferOf)
            (r.val.map workReport) (partialStateOf e) (sortedMap u32Nat (·.val) f) =
          .ok (j.val, partialStateOf e', b.val.map outputOf, u.val.map gasUseOf, td.val.map transferOf) ∧
        StateInv e' ∧ j.val ≤ r.length
      | .Err err =>
        JAM.accSeq (paramsOf params) (octets32 entropy) slot.val fuel.val g.val (t.val.map transferOf)
            (r.val.map workReport) (partialStateOf e) (sortedMap u32Nat (·.val) f) = .error (accErrorOf err) ⦄ :=
  SeqR.acc_seq_spec _ _ _ memRel (invokeRefinesInv_interp h64) memory_memOK hashRefines_model h64 params entropy
    slot fuel inv g t r e f he hf hfits hseq


/-- `acc_seq_model` with the proved `jam_hash::Blake2b` in place of jam-lean's Blake2b: the
    Blake2b-256 hypothesis is discharged by `Refines.JamHash.Blake2b.blake2b_hashRefines`. -/
theorem acc_seq_blake2b (h64 : 2 ^ 32 < Usize.max) (params : jam_work.Params) (entropy : Std.Array U8 32#usize)
    (slot : U32) (fuel : U128) (inv : _) (g : I128) (t : Slice jam_work.DeferredTransfer)
    (r : Slice jam_codec.WorkReport) (e : ctx.PartialState) (f : jam_collections.SortedMap U32 U64)
    (he : StateInv e) (hf : MapInv u32Nat f)
    (hfits : Spec.Acc.SeqFits (paramsOf params) (octets32 entropy) slot.val fuel.val g.val (t.val.map transferOf)
      (r.val.map workReport) (partialStateOf e) (sortedMap u32Nat (·.val) f))
    (hseq : SeqOK (paramsOf params) (octets32 entropy) slot.val fuel.val g.val (t.val.map transferOf)
      (r.val.map workReport) (partialStateOf e) (sortedMap u32Nat (·.val) f)) :
    seq.acc_seq invoke.Interp.Insts.Jam_accumulateInvokeInvokeMemory jam_pvm.memory.Memory.Insts.Jam_pvmMemMem
        jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256 inv params entropy slot fuel g t r e f ⦃ x =>
      match x.1 with
      | .Ok (j, e', b, u, td) =>
        JAM.accSeq (paramsOf params) (octets32 entropy) slot.val fuel.val g.val (t.val.map transferOf)
            (r.val.map workReport) (partialStateOf e) (sortedMap u32Nat (·.val) f) =
          .ok (j.val, partialStateOf e', b.val.map outputOf, u.val.map gasUseOf, td.val.map transferOf) ∧
        StateInv e' ∧ j.val ≤ r.length
      | .Err err =>
        JAM.accSeq (paramsOf params) (octets32 entropy) slot.val fuel.val g.val (t.val.map transferOf)
            (r.val.map workReport) (partialStateOf e) (sortedMap u32Nat (·.val) f) = .error (accErrorOf err) ⦄ :=
  SeqR.acc_seq_spec _ _ _ memRel (invokeRefinesInv_interp h64) memory_memOK Refines.JamHash.Blake2b.blake2b_hashRefines h64 params entropy
    slot fuel inv g t r e f he hf hfits hseq
end Refines.JamAccumulate.Models
