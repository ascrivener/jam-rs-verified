import Refines.JamAccumulate.Outer
import Refines.JamAccumulate.HandlerSim
import Spec.JamAccumulate.PsiA
import Spec.JamPvm.PsiMSim

/-! # Ψ_A refines jam-lean's (GP v0.8.1 eq. `accinvocation`)

`crates/jam-accumulate/src/psi_a.rs` against jam-lean's `psiA` (through `Spec.Acc.psiA_eq`,
`psiARun_eq`, `initImplications_eq`). $\Psi_M$ is the `Invoke` parameter (`InvokeRefinesInv`, #147),
the handler the accumulation child's `AccHandler` (`acc_handler_refines`, `acc_handler_step`), related to
jam-lean's `accHostFn` by `Spec.Pvm.psiM_sim`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamAccumulate.PsiA

open jam_accumulate Bridge Bridge.Account Bridge.JamCollections Bridge.Acc Bridge.Work
  Refines.JamCollections

/-! ## Crediting the incoming transfers -/

/-- The balance and supervisor-balance totals of the transfers among `l`. -/
def balIn (l : List JAM.AccumulateInput) : Nat :=
  (((Spec.Acc.xfersIn l).filter (!·.destSupervisor)).map (·.amount)).sum

def supIn (l : List JAM.AccumulateInput) : Nat :=
  (((Spec.Acc.xfersIn l).filter (·.destSupervisor)).map (·.amount)).sum

theorem xfersIn_cons_transfer (x : JAM.DeferredTransfer) (l : List JAM.AccumulateInput) :
    Spec.Acc.xfersIn (.transfer x :: l) = x :: Spec.Acc.xfersIn l := rfl

theorem xfersIn_cons_operand (o : JAM.OperandTuple) (l : List JAM.AccumulateInput) :
    Spec.Acc.xfersIn (.operand o :: l) = Spec.Acc.xfersIn l := rfl

/-- One input's balance and supervisor-balance credit, and whether it is a transfer. -/
def balOf : JAM.AccumulateInput → Nat
  | .transfer x => if x.destSupervisor then 0 else x.amount
  | .operand _ => 0

def supOf : JAM.AccumulateInput → Nat
  | .transfer x => if x.destSupervisor then x.amount else 0
  | .operand _ => 0

def isXferOf : JAM.AccumulateInput → Bool
  | .transfer _ => true
  | .operand _ => false

theorem balIn_cons (i : JAM.AccumulateInput) (l : List JAM.AccumulateInput) :
    balIn (i :: l) = balOf i + balIn l := by
  cases i with
  | operand o => simp [balIn, balOf, xfersIn_cons_operand]
  | transfer x => cases h : x.destSupervisor <;> simp [balIn, balOf, xfersIn_cons_transfer, h]

theorem supIn_cons (i : JAM.AccumulateInput) (l : List JAM.AccumulateInput) :
    supIn (i :: l) = supOf i + supIn l := by
  cases i with
  | operand o => simp [supIn, supOf, xfersIn_cons_operand]
  | transfer x => cases h : x.destSupervisor <;> simp [supIn, supOf, xfersIn_cons_transfer, h]

theorem xfersIn_isEmpty_cons (i : JAM.AccumulateInput) (l : List JAM.AccumulateInput) :
    (!(Spec.Acc.xfersIn (i :: l)).isEmpty) = (isXferOf i || !(Spec.Acc.xfersIn l).isEmpty) := by
  cases i with
  | operand o => simp [isXferOf, xfersIn_cons_operand]
  | transfer x => simp [isXferOf, xfersIn_cons_transfer]

theorem bal_amount_spec (i : jam_work.AccumulateInput) :
    psi_a.bal_amount i ⦃ r => r.val = balOf (inputOf i) ⦄ := by
  unfold psi_a.bal_amount
  cases i with
  | Operand o => simp [balOf, inputOf]
  | Transfer t => cases h : t.dest_supervisor <;> simp [balOf, inputOf, transferOf, h]

theorem sup_amount_spec (i : jam_work.AccumulateInput) :
    psi_a.sup_amount i ⦃ r => r.val = supOf (inputOf i) ⦄ := by
  unfold psi_a.sup_amount
  cases i with
  | Operand o => simp [supOf, inputOf]
  | Transfer t => cases h : t.dest_supervisor <;> simp [supOf, inputOf, transferOf, h]

theorem is_transfer_spec (i : jam_work.AccumulateInput) :
    psi_a.is_transfer i ⦃ r => r = isXferOf (inputOf i) ⦄ := by
  unfold psi_a.is_transfer
  cases i <;> simp [isXferOf, inputOf]

theorem transfer_sums_loop_spec (inputs : Slice jam_work.AccumulateInput) (tb ts : U64) (any : Bool)
    (k : Usize) (hk : k.val ≤ inputs.length)
    (hb : tb.val + balIn ((inputs.val.drop k.val).map inputOf) < 2 ^ 64)
    (hs : ts.val + supIn ((inputs.val.drop k.val).map inputOf) < 2 ^ 64) :
    psi_a.transfer_sums_loop inputs tb ts any k ⦃ r =>
      r.1.val = tb.val + balIn ((inputs.val.drop k.val).map inputOf) ∧
      r.2.1.val = ts.val + supIn ((inputs.val.drop k.val).map inputOf) ∧
      r.2.2 = (any || !(Spec.Acc.xfersIn ((inputs.val.drop k.val).map inputOf)).isEmpty) ⦄ := by
  unfold psi_a.transfer_sums_loop
  simp only []
  split
  · have hlt : k.val < inputs.val.length := by scalar_tac
    step as ⟨ai, hai⟩
    have hdrop : (inputs.val.drop k.val).map inputOf =
        inputOf ai :: (inputs.val.drop (k.val + 1)).map inputOf := by
      rw [List.drop_eq_getElem_cons hlt, ← hai]; rfl
    rw [hdrop, balIn_cons] at hb; rw [hdrop, supIn_cons] at hs
    rw [hdrop, balIn_cons, supIn_cons, xfersIn_isEmpty_cons]
    step with bal_amount_spec ai as ⟨i1, hi1⟩
    step as ⟨tb1, htb1⟩
    step with sup_amount_spec ai as ⟨i2, hi2⟩
    step as ⟨ts1, hts1⟩
    have hany : (if any then ok true else psi_a.is_transfer ai) ⦃ r =>
        r = (any || isXferOf (inputOf ai)) ⦄ := by
      split
      · simp_all
      · apply WP.spec_mono (is_transfer_spec ai); intro r hr; simp_all
    step with hany as ⟨any1, hany1⟩
    step as ⟨k1, hk1⟩
    apply WP.spec_mono (transfer_sums_loop_spec inputs tb1 ts1 any1 k1 (by scalar_tac)
      (by rw [hk1, htb1, hi1]; omega) (by rw [hk1, hts1, hi2]; omega))
    intro r hr
    rw [hk1, htb1, hi1, hts1, hi2, hany1] at hr
    refine ⟨by rw [hr.1]; omega, by rw [hr.2.1]; omega, by rw [hr.2.2]; simp [Bool.or_assoc]⟩
  · simp only [WP.spec_ok]
    simp [List.drop_eq_nil_of_le (show inputs.val.length ≤ k.val by scalar_tac), balIn, supIn,
      Spec.Acc.xfersIn]
termination_by inputs.length - k.val
decreasing_by all_goals scalar_decr_tac

theorem transfer_sums_spec (inputs : Slice jam_work.AccumulateInput)
    (hb : balIn (inputs.val.map inputOf) < 2 ^ 64) (hs : supIn (inputs.val.map inputOf) < 2 ^ 64) :
    psi_a.transfer_sums inputs ⦃ r =>
      r.1.val = balIn (inputs.val.map inputOf) ∧ r.2.1.val = supIn (inputs.val.map inputOf) ∧
      r.2.2 = !(Spec.Acc.xfersIn (inputs.val.map inputOf)).isEmpty ⦄ := by
  unfold psi_a.transfer_sums
  apply WP.spec_mono (transfer_sums_loop_spec inputs 0#u64 0#u64 false 0#usize (by simp)
    (by simpa using hb) (by simpa using hs))
  intro r hr; simpa using hr

/-- The credited account, on jam-lean's side. -/
abbrev creditAcct (a : JAM.ServiceAccount) (tb ts : Nat) : JAM.ServiceAccount :=
  { a with balance := a.balance + tb, supervisorBalance := a.supervisorBalance + ts }

theorem credited_spec (a : jam_account.ServiceAccount) (tb ts : U64) (ha : AcctInv a)
    (hb : a.balance.val + tb.val < 2 ^ 64) (hs : a.supervisor_balance.val + ts.val < 2 ^ 64) :
    psi_a.credited a tb ts ⦃ r => accountOf r = creditAcct (accountOf a) tb.val ts.val ∧ AcctInv r ⦄ := by
  unfold psi_a.credited
  have hcl : jam_account.ServiceAccount.Insts.CoreCloneClone.clone a = ok a := cloneId_account a
  rw [hcl]; simp only [bind_ok]
  step as ⟨b1, hb1⟩
  step as ⟨s1, hs1⟩
  refine ⟨?_, ha⟩
  simp only [accountOf, creditAcct, hb1, hs1]

theorem credited_in_spec (d : jam_collections.SortedMap U32 jam_account.ServiceAccount) (s : U32)
    (tb ts : U64) (hd : AccountsInv d)
    (hfit : ∀ a, (accountsOf d).get? s.val = some a →
      a.balance + tb.val < 2 ^ 64 ∧ a.supervisorBalance + ts.val < 2 ^ 64) :
    psi_a.credited_in d s tb ts ⦃ r =>
      r.map accountOf = ((accountsOf d).get? s.val).map (creditAcct · tb.val ts.val) ∧
      ∀ a, r = some a → AcctInv a ⦄ := by
  unfold psi_a.credited_in
  step with Refines.JamAccumulate.Outer.sortedMap_get_mem_spec _ u32Nat accountOf u32_keyRefines d s hd.1
    as ⟨o, ho, hmem⟩
  have hget : (accountsOf d).get? s.val = o.map accountOf := by
    rw [Std.ExtTreeMap.get?_eq_getElem?, ho]; rfl
  rw [hget] at hfit ⊢
  cases o with
  | none => simp
  | some a =>
    obtain ⟨e, he, hea⟩ := hmem a rfl
    have ha : AcctInv a := hea ▸ hd.2 e he
    obtain ⟨h1, h2⟩ := hfit (accountOf a) rfl
    step with credited_spec a tb ts ha (by simpa [accountOf] using h1) (by simpa [accountOf] using h2)
      as ⟨a2, ha2, hinv2⟩
    refine ⟨by simp [ha2], fun x hx => by cases hx; exact hinv2⟩

theorem copy_bytes_spec (b : Slice U8) : psi_a.copy_bytes b ⦃ r => r.val = b.val ⦄ := by
  unfold psi_a.copy_bytes
  apply WP.spec_mono (Bridge.extend_from_slice_u8_spec (alloc.vec.Vec.new U8) b (by simp))
  intro r hr; simpa using hr

theorem code_of_spec (a : jam_account.ServiceAccount) (ha : AcctInv a) :
    psi_a.code_of a ⦃ r => r.map vblob = (accountOf a).code ⦄ := by
  unfold psi_a.code_of
  step with Refines.JamAccumulate.Outer.sortedMap_get_mem_spec _ octets32 bytes octets32_keyRefines
    a.preimages a.code_hash ha.2 as ⟨o, ho, _⟩
  rw [Spec.Acc.code_eq]
  have hget : (accountOf a).preimages.get? (accountOf a).codeHash = o.map bytes := by
    rw [Std.ExtTreeMap.get?_eq_getElem?, ho]; rfl
  rw [hget]
  cases o with
  | none => simp
  | some c =>
    simp only [Option.map_some]
    step with copy_bytes_spec (alloc.vec.Vec.deref c) as ⟨v, hv⟩
    simp only [Option.map_some, vblob, bytes, hv, alloc.vec.Vec.deref, Slice.from_val]

theorem code_in_spec (d : jam_collections.SortedMap U32 jam_account.ServiceAccount) (s : U32)
    (hd : AccountsInv d) :
    psi_a.code_in d s ⦃ r => r.map vblob = ((accountsOf d).get? s.val).bind (·.code) ⦄ := by
  unfold psi_a.code_in
  step with Refines.JamAccumulate.Outer.sortedMap_get_mem_spec _ u32Nat accountOf u32_keyRefines d s hd.1
    as ⟨o, ho, hmem⟩
  have hget : (accountsOf d).get? s.val = o.map accountOf := by
    rw [Std.ExtTreeMap.get?_eq_getElem?, ho]; rfl
  rw [hget]
  cases o with
  | none => simp
  | some a =>
    obtain ⟨e, he, hea⟩ := hmem a rfl
    have ha : AcctInv a := hea ▸ hd.2 e he
    simpa using code_of_spec a ha

theorem psi_a_args_spec (slot s : U32) (n : Usize) :
    psi_a.psi_a_args slot s n ⦃ r =>
      bytes r = JAM.Codec.nat slot.val ++ JAM.Codec.nat s.val ++ JAM.Codec.nat n.val ∧ r.val.length ≤ 27 ⦄ := by
  unfold psi_a.psi_a_args
  have hU : 27 ≤ Usize.max := by scalar_tac
  step as ⟨i, hi⟩
  step with Refines.JamCodec.encode_nat_spec i (alloc.vec.Vec.new U8) (by simp; omega) as ⟨a1, ha1⟩
  have hl1 : a1.val.length ≤ 9 := by
    have := congrArg List.length ha1; simp at this; have := Spec.Codec.length_nat_le i.val; omega
  step as ⟨i1, hi1⟩
  step with Refines.JamCodec.encode_nat_spec i1 a1 (by omega) as ⟨a2, ha2⟩
  have hl2 : a2.val.length ≤ 18 := by
    have := congrArg List.length ha2; simp at this; have := Spec.Codec.length_nat_le i1.val; omega
  step as ⟨i2, hi2⟩
  step with Refines.JamCodec.encode_nat_spec i2 a2 (by omega) as ⟨a3, ha3⟩
  have hiv : i.val = slot.val := by rw [hi]; simp [UScalar.cast_val_eq]; scalar_tac
  have hi1v : i1.val = s.val := by rw [hi1]; simp [UScalar.cast_val_eq]; scalar_tac
  have hi2v : i2.val = n.val := by
    rw [hi2, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
    apply Nat.mod_eq_of_lt; have := Bridge.Pvm.usize_max_lt; scalar_tac
  refine ⟨?_, ?_⟩
  · rw [ha3, ha2, ha1, hiv, hi1v, hi2v]; simp [alloc.vec.Vec.new]
  · have := congrArg List.length ha3; simp at this; have := Spec.Codec.length_nat_le i2.val; omega

theorem hash_of_loop_spec (out : Slice U8) (hout : out.val.length = 32) (y : Std.Array U8 32#usize)
    (i : Usize) (hi : i.val ≤ 32) (hy : ∀ j < i.val, y.val[j]? = out.val[j]?) :
    psi_a.hash_of_loop out y i ⦃ r => r.val = out.val ⦄ := by
  unfold psi_a.hash_of_loop
  split
  · have hlt : i.val < 32 := by scalar_tac
    step as ⟨i1, hi1⟩
    step as ⟨a, ha⟩
    step as ⟨i2, hi2⟩
    apply hash_of_loop_spec out hout a i2 (by scalar_tac)
    intro j hj
    rw [ha]
    simp only [Std.Array.set_val_eq]
    rw [List.getElem?_set]
    by_cases hji : j = i.val
    · subst hji
      have hl : i.val < y.val.length := by simp; omega
      simp only [hl, if_true]
      rw [hi1, List.getElem?_eq_getElem (by omega)]
    · simp only [Ne.symm hji, ite_false]
      exact hy j (by omega)
  · simp only [WP.spec_ok]
    have hi32 : i.val = 32 := by scalar_tac
    apply List.ext_getElem? 
    intro j
    by_cases hj : j < 32
    · exact hy j (by omega)
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
termination_by 32 - i.val
decreasing_by scalar_decr_tac

theorem hash_of_spec (out : Slice U8) (hout : out.val.length = 32) :
    psi_a.hash_of out ⦃ r => octets32 r = sbytes out ⦄ := by
  unfold psi_a.hash_of
  apply WP.spec_mono (hash_of_loop_spec out hout _ 0#usize (by simp) (by simp))
  intro r hr
  simp [octets32, sbytes, hr]

/-! ## The initial implications -/

theorem init_implications_spec {T : Type} (inst : jam_shuffle.Hasher T) (hH : HashRefines inst.hash256)
    (e : ctx.PartialState) (s slot : U32) (entropy : Std.Array U8 32#usize)
    (m : jam_collections.SortedSet U32) (he : StateInv e) (hm : SetInv u32Nat m) :
    psi_a.init_implications inst e s slot entropy m ⦃ x =>
      implicationsOf x = JAM.initImplications (partialStateOf e) s.val slot.val (octets32 entropy)
        (sortedSet u32Nat m) ∧ ImplInv x ⦄ := by
  unfold psi_a.init_implications
  have hU : 64 ≤ Usize.max := by scalar_tac
  step as ⟨i, hi⟩
  have hiv : i.val = s.val := by rw [hi]; simp [UScalar.cast_val_eq]; scalar_tac
  step with Refines.JamCodec.encode_nat_spec i (alloc.vec.Vec.new U8) (by simp; omega) as ⟨buf, hbuf⟩
  have hl1 : buf.val.length ≤ 9 := by
    have := congrArg List.length hbuf; simp at this; have := Spec.Codec.length_nat_le i.val; omega
  step as ⟨s1, hs1⟩
  step with Bridge.extend_from_slice_u8_spec buf s1 (by rw [hs1]; simp; omega) as ⟨buf1, hbuf1⟩
  step as ⟨i1, hi1⟩
  have hi1v : i1.val = slot.val := by rw [hi1]; simp [UScalar.cast_val_eq]; scalar_tac
  step with Refines.JamCodec.encode_nat_spec i1 buf1 (by rw [hbuf1, hs1]; simp; omega) as ⟨buf2, hbuf2⟩
  obtain ⟨h, hh, hho⟩ := Refines.JamAccount.hash_sbytes hH (alloc.vec.Vec.deref buf2)
  simp only [hh, bind_ok]
  have hpre : sbytes (alloc.vec.Vec.deref buf2) =
      JAM.Codec.nat s.val ++ octets32 entropy ++ JAM.Codec.nat slot.val := by
    have : sbytes (alloc.vec.Vec.deref buf2) = bytes buf2 := by simp [sbytes, bytes, alloc.vec.Vec.deref]
    rw [this, hbuf2]
    have hb0 : bytes buf = JAM.Codec.nat i.val := by simpa [alloc.vec.Vec.new] using hbuf
    have hb1 : bytes buf1 = bytes buf ++ octets32 entropy := by
      simp only [bytes_def, hbuf1, List.map_append, hs1]; simp [octets32]
    rw [hb1, hb0, hiv, hi1v]
  rw [hpre] at hho
  step as ⟨s3, hs3⟩
  step with Refines.JamCodec.decode_le_spec s3 0#usize 4#usize (by simp) (by rw [hs3]; simp) as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  have hi5lt : i5.val < 2 ^ 32 - 65536 - 256 := by rw [hi5, hi4, hi3]; exact Nat.mod_lt _ (by decide)
  step as ⟨i6, hi6⟩
  step with sortedMap_len_spec _ u32Nat accountOf e.accounts he.1.1 as ⟨i7, hi7⟩
  step as ⟨i8, hi8⟩
  have hi8v : i8.val = i7.val := by
    rw [hi8, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
    apply Nat.mod_eq_of_lt; have := Bridge.Pvm.usize_max_lt; scalar_tac
  have hsz : i7.val < 2 ^ 32 + 1 := by
    have := Refines.JamAccumulate.Outer.mapInv_u32_length e.accounts he.1.1
    rw [hi7, ← Refines.JamAccumulate.Outer.mapInv_length_size u32Nat accountOf e.accounts he.1.1]; omega
  step as ⟨fuel, hfuel⟩
  step with Refines.JamAccumulate.check_id_loop_spec e.accounts i6 fuel he.1.1 (by omega) as ⟨nf, hnf, hnflt⟩
  step as ⟨i9, hi9⟩
  have hi9v : i9.val = nf.val := by
    rw [hi9, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; exact Nat.mod_eq_of_lt hnflt
  refine ⟨?_, ⟨he, by simp [SetInv, Spec.Collections.Asc, alloc.vec.Vec.new], hm⟩⟩
  rw [Spec.Acc.initImplications_eq]
  have hdec : i2.val = PVM.Num.decodeLE ((JAM.Blake2b.hash256
      ⟨(JAM.Codec.nat s.val ++ octets32 entropy ++ JAM.Codec.nat slot.val).toArray⟩).toList.take 4) := by
    rw [hi2, ← hho, hs3]; simp [sbytes, octets]
  have hnext : i9.val = JAM.checkId (partialStateOf e).accounts ((partialStateOf e).accounts.size + 1)
      (PVM.Num.decodeLE ((JAM.Blake2b.hash256
        ⟨(JAM.Codec.nat s.val ++ octets32 entropy ++ JAM.Codec.nat slot.val).toArray⟩).toList.take 4) %
        (2 ^ 32 - JAM.Constants.Cminpublicindex - 2 ^ 8) + JAM.Constants.Cminpublicindex) := by
    rw [hi9v, hnf, hfuel, hi8v, hi7, hi6, hi5, hi4, hi3, hdec]
    simp [accountsOf, partialStateOf, JAM.Constants.Cminpublicindex]
  simp only [implicationsOf, hnext]
  simp [sortedSet, alloc.vec.Vec.new]

end Refines.JamAccumulate.PsiA
