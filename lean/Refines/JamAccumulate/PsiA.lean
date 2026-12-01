import Refines.JamAccumulate.Outer
import Refines.JamAccumulate.Queue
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

open jam_accumulate Bridge Bridge.Account Bridge.JamCollections Bridge.Acc Bridge.Work Bridge.Pvm Refines.JamPvm
  Refines.JamAccumulate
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

theorem init_implications_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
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

/-! ## The run -/

theorem unchanged_spec (st : ctx.PartialState) (m : jam_collections.SortedSet U32) (hst : StateInv st)
    (hm : SetInv u32Nat m) :
    psi_a.unchanged st m ⦃ r =>
      accOutOf r = ⟨partialStateOf st, sortedSet u32Nat m, [], none, 0, ∅⟩ ∧ AccOutInv r ⦄ := by
  unfold psi_a.unchanged
  simp only [WP.spec_ok]
  refine ⟨?_, hst, hm, by simp [SetInv, Spec.Collections.Asc, alloc.vec.Vec.new]⟩
  simp [accOutOf, sortedSet, alloc.vec.Vec.new]

theorem out_of_spec (x : ctx.Implications) (y : Option (Std.Array U8 32#usize)) (u : U64)
    (hx : ImplInv x) :
    psi_a.out_of x y u ⦃ r =>
      accOutOf r = ⟨(implicationsOf x).state, (implicationsOf x).modified, (implicationsOf x).xfers,
        y.map octets32, u.val, (implicationsOf x).provisions⟩ ∧ AccOutInv r ⦄ := by
  unfold psi_a.out_of
  simp only [WP.spec_ok]
  exact ⟨rfl, hx.1, hx.2.2, hx.2.1⟩

/-- The jam-lean environment of Ψ_A's run on code `c`. -/
abbrev envAt (params : jam_work.Params) (entropy : Std.Array U8 32#usize) (slot : U32)
    (inputs : alloc.vec.Vec jam_work.AccumulateInput) (c : alloc.vec.Vec U8) : JAM.AccEnv :=
  { params := paramsOf params, slot := slot.val, entropy := octets32 entropy,
    inputs := inputs.val.map inputOf, code := vblob c }

theorem psi_a_run_spec {I M T : Type} (invI : invoke.Invoke I M) (memI : jam_pvm.mem.Mem M)
    (inst : jam_hash.Blake2b256 T) (R : M → PVM.Memory → Prop)
    (hinv : InvokeRefinesInv invI R) (hok : MemOK memI R) (hH : HashRefines inst.hash256)
    (h64 : 2 ^ 32 < Usize.max)
    (inv : I) (params : jam_work.Params) (entropy : Std.Array U8 32#usize) (st : ctx.PartialState)
    (slot s : U32) (g : U64) (inputs : alloc.vec.Vec jam_work.AccumulateInput)
    (m : jam_collections.SortedSet U32)
    (hst : StateInv st) (hm : SetInv u32Nat m)
    (hself : ((accountsOf st.accounts).get? s.val).isSome = true)
    (hbal : Spec.Acc.BalanceBound (accountsOf st.accounts))
    (henv : (JAM.Codec.varSeq JAM.AccumulateInput.encode (inputs.val.map inputOf)).length ≤ Usize.max)
    (hcap : ∀ k a, (accountsOf st.accounts).get? k = some a →
      a.entries.size + g.val / 2193 < 2 ^ 64 - 1) :
    psi_a.psi_a_run invI memI inst inv params entropy st slot s g inputs m ⦃ r =>
      accOutOf r.1 = JAM.psiARun (paramsOf params) (octets32 entropy) (partialStateOf st) slot.val s.val
        g.val (inputs.val.map inputOf) (sortedSet u32Nat m) ∧ AccOutInv r.1 ⦄ := by
  unfold psi_a.psi_a_run
  rw [Spec.Acc.psiARun_eq]
  step with code_in_spec st.accounts s hst.1 as ⟨code, hcode⟩
  have hc : ((partialStateOf st).accounts.get? s.val).bind (·.code) = code.map vblob := hcode.symm
  rw [hc]
  cases code with
  | none =>
    simp only [Option.map_none]
    step with unchanged_spec st m hst hm as ⟨ao, hao, haoi⟩
    exact ⟨hao, haoi⟩
  | some c =>
    simp only [Option.map_some]
    have hsize : (vblob c).size = c.val.length := by simp [vblob, bytes]
    split
    · rename_i hgt
      have hgt' : (vblob c).size > JAM.Constants.Cmaxservicecodesize := by
        rw [hsize]; simp [psi_a.MAX_SERVICE_CODE] at hgt; simp [JAM.Constants.Cmaxservicecodesize]; scalar_tac
      simp only [hgt', ↓reduceIte]
      step with unchanged_spec st m hst hm as ⟨ao, hao, haoi⟩
      exact ⟨hao, haoi⟩
    · rename_i hle
      have hle' : ¬ (vblob c).size > JAM.Constants.Cmaxservicecodesize := by
        rw [hsize]; simp [psi_a.MAX_SERVICE_CODE] at hle; simp [JAM.Constants.Cmaxservicecodesize]; scalar_tac
      simp only [hle', ↓reduceIte]
      step with psi_a_args_spec slot s (alloc.vec.Vec.len inputs) as ⟨args, hargs, hargsl⟩
      step with init_implications_spec inst hH st s slot entropy m hst hm as ⟨x, hx, hxinv⟩
      have hcl : ctx.Implications.Insts.CoreCloneClone.clone x = ok x := cloneId_implications x
      rw [hcl]; simp only [bind_ok]
      step with copy_bytes_spec (alloc.vec.Vec.deref c) as ⟨b, hb⟩
      simp only [psi_a.clone_params, bind_ok]
      -- The jam-lean side, in terms of the Rust values.
      have hmin : min g.val (2 ^ 64 - 1) = g.val := by scalar_tac
      have hlen : (inputs.val.map inputOf).length = (alloc.vec.Vec.len inputs).val := by simp
      rw [hmin, hlen, ← hx]
      have hbA : byteArray (alloc.vec.Vec.deref b) = vblob c := by
        simp [byteArray, vblob, bytes, alloc.vec.Vec.deref, hb]
      have haA : byteArray (alloc.vec.Vec.deref args) = ⟨(JAM.Codec.nat slot.val ++ JAM.Codec.nat s.val ++
          JAM.Codec.nat (alloc.vec.Vec.len inputs).val).toArray⟩ := by
        rw [← hargs]; simp [byteArray, bytes, alloc.vec.Vec.deref]
      -- The handler's initial state and its invariant.
      let h0 : handler.AccHandler T :=
        { env := { params := params, slot := slot, entropy := entropy, inputs := inputs, code := c },
          ctx := { x := x, y := x }, hasher := () }
      have henv0 : envOf h0.env = envAt params entropy slot inputs c := rfl
      have hctx0 : ctxOf h0.ctx = (implicationsOf x, implicationsOf x) := rfl
      have hI0 : InvBelow (HInv (envAt params entropy slot inputs c)) h0 g.val := by
        intro g' hg'
        have hxs : (implicationsOf x).state = partialStateOf st := by rw [hx]; rfl
        have hxx : (implicationsOf x).xfers = [] := by rw [hx]; rfl
        have hxp : (implicationsOf x).provisions = ∅ := by rw [hx]; rfl
        refine ⟨henv0, henv, ⟨hxinv, hxinv⟩, ?_, ?_, ?_, ?_, ?_⟩
        · show ((implicationsOf x).state.accounts.get? x.id.val).isSome = true
          have hid : x.id.val = s.val := by
            have := congrArg JAM.Implications.id hx
            rw [Spec.Acc.initImplications_eq] at this; simpa [implicationsOf] using this
          rw [hxs, hid]; exact hself
        · show Spec.Acc.BalanceBound (implicationsOf x).state.accounts
          rw [hxs]; exact hbal
        · show Spec.Acc.BalanceBound (implicationsOf x).state.accounts
          rw [hxs]; exact hbal
        · show 575 * (implicationsOf x).xfers.length + 3980 * (implicationsOf x).provisions.size + g' ≤ 2 ^ 64 - 1
          rw [hxx, hxp]; simp; scalar_tac
        · intro k a hk
          show a.entries.size + g' / 2193 < 2 ^ 64 - 1
          rw [show (ctxOf h0.ctx).1.state = partialStateOf st from hxs] at hk
          have := hcap k a hk
          have : g' / 2193 ≤ g.val / 2193 := Nat.div_le_div_right hg'
          omega
      have hinvk := hinv (handler.AccHandler.Insts.Jam_pvmPsi_hHost inst memI)
        (accHandlerFn (envAt params entropy slot inputs c)) (HInv (envAt params entropy slot inputs c))
        (accHandlerFn_gasNonIncreasing _) (acc_handler_refines inst hH memI R hok _ h64)
        inv (alloc.vec.Vec.deref b) (alloc.vec.Vec.deref args) 5#usize g h0 hI0
      step with hinvk as ⟨res, inv1, h, hr1, hr2, hr3, hr4⟩
      obtain ⟨u, o⟩ := res
      simp only [psiMOf, hbA, haA] at hr1 hr2 hr3
      -- Ψ_M over the Rust handler is Ψ_M over jam-lean's accHostFn, through ctxOf.
      have hsim := Spec.Pvm.psiM_sim (accHandlerFn (envAt params entropy slot inputs c))
        (JAM.accHostFn (envAt params entropy slot inputs c)) (fun h => ctxOf h.ctx)
        (HInv (envAt params entropy slot inputs c))
        (fun n gas ω μ h hI => acc_handler_step inst hH _ h64 n gas ω μ h hI)
        (vblob c) 5 (UInt64.ofNat g.val) ⟨(JAM.Codec.nat slot.val ++ JAM.Codec.nat s.val ++
          JAM.Codec.nat (alloc.vec.Vec.len inputs).val).toArray⟩ h0
        (by rw [UInt64.toNat_ofNat']; rw [Nat.mod_eq_of_lt (by scalar_tac)]; exact hI0)
      obtain ⟨e1, e2, e3, e4⟩ := hsim
      simp only [hctx0] at e1 e2 e3
      have h5 : ((5#usize : Usize).val) = 5 := rfl
      simp only [h5] at hr1 hr2 hr3 hr4
      rw [hr3] at hr4
      rw [e1] at hr1
      rw [e2] at hr2
      set JR := PVM.psiM (vblob c) 5 (UInt64.ofNat g.val) ⟨(JAM.Codec.nat slot.val ++ JAM.Codec.nat s.val ++
          JAM.Codec.nat (alloc.vec.Vec.len inputs).val).toArray⟩ (JAM.accHostFn (envAt params entropy slot inputs c))
          (implicationsOf x, implicationsOf x) with hJR
      have hctxF : ctxOf h.ctx = JR.2.2 := by rw [hr3]; exact e3
      have hIF : CtxInv h.ctx := by rw [hr3]; exact (hr4 0 (Nat.zero_le _)).2.2.1
      clear e1 e2 e3 e4 hr3 hr4 hI0 hinvk
      have hx' : implicationsOf h.ctx.x = JR.2.2.1 := congrArg Prod.fst hctxF
      have hy' : implicationsOf h.ctx.y = JR.2.2.2 := congrArg Prod.snd hctxF
      clear_value JR
      cases o with
      | Panic =>
        have ho : JR.2.1 = .panic := by rw [← hr2]; rfl
        simp only [ho]
        step with out_of_spec h.ctx.y h.ctx.y.yield_ u hIF.2 as ⟨ao, hao, haoi⟩
        refine ⟨?_, haoi⟩
        rw [hao, ← hy', hr1]; rfl
      | Oog =>
        have ho : JR.2.1 = .oog := by rw [← hr2]; rfl
        simp only [ho]
        step with out_of_spec h.ctx.y h.ctx.y.yield_ u hIF.2 as ⟨ao, hao, haoi⟩
        refine ⟨?_, haoi⟩
        rw [hao, ← hy', hr1]; rfl
      | Ok out =>
        have ho : JR.2.1 = .ok (byteArray (alloc.vec.Vec.deref out)) := by rw [← hr2]; rfl
        simp only [ho]
        have hsz : (byteArray (alloc.vec.Vec.deref out)).size = out.val.length := by
          simp [byteArray, alloc.vec.Vec.deref]
        split
        · rename_i h32
          have h32v : out.val.length = 32 := by rw [← hsz]; exact h32
          have hl : alloc.vec.Vec.len out = 32#usize := by
            apply UScalar.eq_of_val_eq; simp [h32v]
          simp only [Aeneas.Std.uncurry, hl, ↓reduceIte]
          step with hash_of_spec (alloc.vec.Vec.deref out) (by simpa [alloc.vec.Vec.deref] using h32v)
            as ⟨a, ha⟩
          step with out_of_spec h.ctx.x (some a) u hIF.1 as ⟨ao, hao, haoi⟩
          refine ⟨?_, haoi⟩
          rw [hao, ← hx', hr1, Option.map_some, ha]
          simp [byteArray, sbytes]
        · rename_i h32
          have h32v : out.val.length ≠ 32 := by rw [← hsz]; exact h32
          have hl : ¬ alloc.vec.Vec.len out = 32#usize := by
            intro e; apply h32v; have := congrArg UScalar.val e; simpa using this
          simp only [Aeneas.Std.uncurry, hl, ↓reduceIte]
          step with out_of_spec h.ctx.x h.ctx.x.yield_ u hIF.1 as ⟨ao, hao, haoi⟩
          refine ⟨?_, haoi⟩
          rw [hao, ← hx', hr1]; rfl

/-! ## Ψ_A -/

/-- **`psi_a` refines `JAM.psiA`** (Ψ_A, GP v0.8.1 eq. `accinvocation`). For an `Invoke` instance
    meeting the invariant contract (`InvokeRefinesInv`, #147: the interpreter and the recompiler), a
    memory meeting `MemOK`, a hash meeting `HashRefines`, a state satisfying `StateInv`, and `g` the
    gas $\min(g, 2^{64} - 1)$: `psi_a` returns, without panicking, jam-lean's `psiA` result under
    `accOutOf`, satisfying `AccOutInv`. Hypotheses on jam-lean's values:
    * `hfit`: `BalanceBound` of jam-lean's credited state (the total balance after the incoming
      transfers stays below $2^{64}$; from `AccFits`);
    * `henv`: the encoded inputs fit `usize` (the fetch bound, `EnvInv`);
    * `hcap`: each account's storage entries leave room for what the gas could add (`HInv`'s term). -/
theorem psi_a_spec {I M T : Type} (invI : invoke.Invoke I M) (memI : jam_pvm.mem.Mem M)
    (inst : jam_hash.Blake2b256 T) (R : M → PVM.Memory → Prop)
    (hinv : InvokeRefinesInv invI R) (hok : MemOK memI R) (hH : HashRefines inst.hash256)
    (h64 : 2 ^ 32 < Usize.max)
    (inv : I) (params : jam_work.Params) (entropy : Std.Array U8 32#usize) (e : ctx.PartialState)
    (slot s : U32) (g : U64) (inputs : alloc.vec.Vec jam_work.AccumulateInput)
    (he : StateInv e)
    (hfit : ∀ a, (accountsOf e.accounts).get? s.val = some a →
      Spec.Acc.BalanceBound (Spec.Acc.creditedState (partialStateOf e) s.val a (inputs.val.map inputOf)).accounts)
    (henv : (JAM.Codec.varSeq JAM.AccumulateInput.encode (inputs.val.map inputOf)).length ≤ Usize.max)
    (hcap : ∀ k a, (accountsOf e.accounts).get? k = some a →
      a.entries.size + g.val / 2193 < 2 ^ 64 - 1) :
    psi_a.psi_a invI memI inst inv params entropy e slot s g inputs ⦃ r =>
      accOutOf r.1 = JAM.psiA (paramsOf params) (octets32 entropy) (partialStateOf e) slot.val s.val
        g.val (inputs.val.map inputOf) ∧ AccOutInv r.1 ⦄ := by
  unfold psi_a.psi_a
  rw [Spec.Acc.psiA_eq]
  have hcl : ctx.PartialState.Insts.CoreCloneClone.clone e = ok e := cloneId_partialState e
  have hdi : (alloc.vec.Vec.deref inputs).val = inputs.val := by simp [alloc.vec.Vec.deref]
  step with sortedMap_contains_spec _ u32Nat accountOf u32_keyRefines e.accounts s he.1.1 as ⟨b, hb⟩
  have hjget : (partialStateOf e).accounts.get? s.val = (accountsOf e.accounts).get? s.val := rfl
  rw [hjget]
  split
  · rename_i hbt
    obtain ⟨a, ha⟩ : ∃ a, (accountsOf e.accounts).get? s.val = some a := by
      have hc : (accountsOf e.accounts).contains s.val = true := by rw [hbt] at hb; exact hb.symm
      rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?] at hc
      exact Option.isSome_iff_exists.mp hc
    rw [ha]
    simp only []
    -- The credits fit: they are at most the credited account's weight, at most the total.
    have hbalc := hfit a ha
    have hw := Spec.Acc.weight_le_total
      (Spec.Acc.creditedState (partialStateOf e) s.val a (inputs.val.map inputOf)).accounts s.val
      (creditAcct a (balIn (inputs.val.map inputOf)) (supIn (inputs.val.map inputOf))) (by
        simp [Spec.Acc.creditedState, Std.ExtTreeMap.get?_eq_getElem?, balIn, supIn])
    unfold Spec.Acc.BalanceBound at hbalc
    simp only [Spec.Acc.weight, creditAcct] at hw
    have h1 : a.balance + balIn (inputs.val.map inputOf) < 2 ^ 64 := by omega
    have h2 : a.supervisorBalance + supIn (inputs.val.map inputOf) < 2 ^ 64 := by omega
    step with transfer_sums_spec (alloc.vec.Vec.deref inputs) (by rw [hdi]; omega) (by rw [hdi]; omega)
      as ⟨tb, ts, any, htb, hts, hany⟩
    rw [hdi] at htb hts hany
    step with credited_in_spec e.accounts s tb ts he.1 (fun a' ha' => by
      rw [ha] at ha'; cases ha'; rw [htb, hts]; exact ⟨h1, h2⟩) as ⟨a2, ha2, ha2inv⟩
    rw [ha] at ha2
    cases a2 with
    | none => simp at ha2
    | some a21 =>
      simp only [Option.map_some, Option.some.injEq] at ha2
      have hinv21 : AcctInv a21 := ha2inv a21 rfl
      rw [hcl]; simp only [bind_ok]
      have hcapM : e.accounts.val.length < Usize.max := by
        have := Refines.JamAccumulate.Outer.mapInv_u32_length e.accounts he.1.1; omega
      have hins := WP.spec_and
        (sortedMap_insert_spec _ u32Nat accountOf u32_keyRefines e.accounts s a21 he.1.1 hcapM)
        (Refines.JamAccumulate.Outer.sortedMap_insert_vals_spec _ u32Nat u32_keyRefines e.accounts s a21
          he.1.1 hcapM)
      step with hins as ⟨sm, hsm, hsmi, hvals⟩
      step with sortedSet_empty_spec _ u32Nat as ⟨m, hm, hmi⟩
      have hm1 : (if any then jam_collections.SortedSet.insert jam_collections.U32.Insts.Jam_collectionsKey m s
          else ok m) ⦃ m1 => sortedSet u32Nat m1 =
            (if (Spec.Acc.xfersIn (inputs.val.map inputOf)).isEmpty then ∅ else (∅ : Std.ExtTreeSet Nat).insert s.val) ∧
            SetInv u32Nat m1 ⦄ := by
        split
        · rename_i hat
          have hne : (Spec.Acc.xfersIn (inputs.val.map inputOf)).isEmpty = false := by
            rw [hat] at hany; simpa using hany.symm
          apply WP.spec_mono (sortedSet_insert_spec _ u32Nat u32_keyRefines m s hmi (by
            have := sortedSet_toList u32Nat m hmi
            rw [hm] at this
            have hl := congrArg List.length this
            rw [List.length_map, Std.ExtTreeSet.length_toList] at hl
            have : m.val.length = 0 := by rw [← hl]; simp
            rw [this]; scalar_tac))
          intro r hr; rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hr.1, hm]; exact ⟨rfl, hr.2⟩
        · rename_i haf
          have he' : (Spec.Acc.xfersIn (inputs.val.map inputOf)).isEmpty = true := by
            have : any = false := by simpa using haf
            rw [this] at hany; simpa using hany.symm
          simp only [WP.spec_ok, he', ↓reduceIte]; exact ⟨hm, hmi⟩
      step with hm1 as ⟨m1, hm1e, hm1i⟩
      have hsm' : accountsOf sm = (Spec.Acc.creditedState (partialStateOf e) s.val a (inputs.val.map inputOf)).accounts := by
        show sortedMap u32Nat accountOf sm = _
        rw [hsm, ha2, htb, hts]; rfl
      have hst : partialStateOf { e with accounts := sm } =
          Spec.Acc.creditedState (partialStateOf e) s.val a (inputs.val.map inputOf) := by
        simp only [partialStateOf]
        rw [show accountsOf sm = _ from hsm']
        rfl
      have hstinv : StateInv { e with accounts := sm } :=
        ⟨⟨hsmi, fun x hx => by rcases hvals x hx with h | h; exact he.1.2 x h; rw [h]; exact hinv21⟩, he.2⟩
      have hself : ((accountsOf sm).get? s.val).isSome = true := by
        rw [hsm']; simp [Spec.Acc.creditedState, Std.ExtTreeMap.get?_eq_getElem?]
      have hbal' : Spec.Acc.BalanceBound (accountsOf sm) := by rw [hsm']; exact hfit a ha
      have hcap' : ∀ k a', (accountsOf sm).get? k = some a' → a'.entries.size + g.val / 2193 < 2 ^ 64 - 1 := by
        intro k a' hk
        rw [hsm'] at hk
        simp only [Spec.Acc.creditedState, Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert] at hk
        split at hk
        · rename_i hks
          simp only [Option.some.injEq] at hk
          rw [← hk]
          exact hcap s.val a ha
        · rw [← Std.ExtTreeMap.get?_eq_getElem?] at hk; exact hcap k a' hk
      apply WP.spec_mono (psi_a_run_spec invI memI inst R hinv hok hH h64 inv params entropy
        { e with accounts := sm } slot s g inputs m1 hstinv hm1i hself hbal' henv hcap')
      intro r hr
      rw [hst, hm1e] at hr
      exact hr
  · rename_i hbf
    have hnone : (accountsOf e.accounts).get? s.val = none := by
      cases h : (accountsOf e.accounts).get? s.val with
      | none => rfl
      | some a =>
        exfalso
        have hc : (accountsOf e.accounts).contains s.val = true := by
          rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?, h]; rfl
        have hbF : b = false := by simpa using hbf
        rw [hbF] at hb
        have : (sortedMap u32Nat accountOf e.accounts).contains (u32Nat s) = true := hc
        rw [this] at hb; cases hb
    rw [hnone]
    rw [hcl]; simp only [bind_ok]
    step with sortedSet_empty_spec _ u32Nat as ⟨m, hm, hmi⟩
    step with unchanged_spec e m he hmi as ⟨ao, hao, haoi⟩
    refine ⟨?_, haoi⟩
    rw [hao, hm]

/-! ## Δ₁: gas -/

theorem sat_add_spec (a b : U64) : psi_a.sat_add a b ⦃ r => r.val = min (a.val + b.val) (2 ^ 64 - 1) ⦄ := by
  unfold psi_a.sat_add
  step as ⟨i, hi⟩
  split
  · simp only [WP.spec_ok]; scalar_tac
  · step as ⟨c, hc⟩; scalar_tac

theorem free_gas_spec (f : jam_collections.SortedMap U32 U64) (s : U32) (hf : MapInv u32Nat f) :
    psi_a.free_gas f s ⦃ r => r.val = (sortedMap u32Nat (·.val) f).getD s.val 0 ⦄ := by
  unfold psi_a.free_gas
  step with sortedMap_get_spec _ u32Nat (·.val) u32_keyRefines f s hf as ⟨o, ho⟩
  rw [Std.ExtTreeMap.getD_eq_getD_getElem?, show s.val = u32Nat s from rfl, ← ho]
  cases o <;> simp

/-- The gas of the transfers to `s` and of a report's digests for `s`. -/
def xgas (l : List JAM.DeferredTransfer) (s : Nat) : Nat := ((l.filter (·.dest == s)).map (·.gas)).sum

def dgas (w : JAM.WorkReport) (s : Nat) : Nat := ((w.digests.filter (·.service == s)).map (·.gasLimit)).sum

theorem acc_gas_loop0_spec (t : Slice jam_work.DeferredTransfer) (s : U32) (g : U64) (k : Usize)
    (hk : k.val ≤ t.length) :
    psi_a.acc_gas_loop0 t s g k ⦃ r =>
      r.val = min (g.val + xgas ((t.val.drop k.val).map transferOf) s.val) (2 ^ 64 - 1) ⦄ := by
  unfold psi_a.acc_gas_loop0
  simp only []
  split
  · have hlt : k.val < t.val.length := by scalar_tac
    step as ⟨dt, hdt⟩
    have hdrop : (t.val.drop k.val).map transferOf = transferOf dt :: (t.val.drop (k.val + 1)).map transferOf := by
      rw [List.drop_eq_getElem_cons hlt, ← hdt]; rfl
    rw [hdrop]
    split
    · rename_i hds
      step with sat_add_spec g dt.gas as ⟨g1, hg1⟩
      step as ⟨k1, hk1⟩
      apply WP.spec_mono (acc_gas_loop0_spec t s g1 k1 (by scalar_tac))
      intro r hr
      rw [hr, hg1, hk1]
      have : (transferOf dt).dest == s.val := by simp [transferOf, hds]
      simp only [xgas, List.filter_cons, this, ↓reduceIte, List.map_cons, List.sum_cons]
      simp only [transferOf]; omega
    · rename_i hds
      step as ⟨k1, hk1⟩
      apply WP.spec_mono (acc_gas_loop0_spec t s g k1 (by scalar_tac))
      intro r hr
      rw [hr, hk1]
      have : ((transferOf dt).dest == s.val) = false := by
        simp only [transferOf, beq_eq_false_iff_ne, ne_eq]; exact fun e => hds (UScalar.eq_of_val_eq e)
      simp only [xgas, List.filter_cons, this, Bool.false_eq_true, ↓reduceIte]
  · simp only [WP.spec_ok]
    simp [List.drop_eq_nil_of_le (show t.val.length ≤ k.val by scalar_tac), xgas]; scalar_tac
termination_by t.length - k.val
decreasing_by all_goals scalar_decr_tac

theorem report_gas_loop_spec (w : jam_codec.WorkReport) (s : U32) (g : U64) (j : Usize)
    (hj : j.val ≤ w.digests.length) :
    psi_a.report_gas_loop w s g j ⦃ r =>
      r.val = min (g.val + (((w.digests.val.drop j.val).map workDigest).filter (·.service == s.val)
        |>.map (·.gasLimit)).sum) (2 ^ 64 - 1) ⦄ := by
  unfold psi_a.report_gas_loop
  simp only []
  split
  · have hlt : j.val < w.digests.val.length := by scalar_tac
    step as ⟨wd, hwd⟩
    have hdrop : (w.digests.val.drop j.val).map workDigest =
        workDigest wd :: (w.digests.val.drop (j.val + 1)).map workDigest := by
      rw [List.drop_eq_getElem_cons hlt, hwd]; rfl
    rw [hdrop]
    split
    · rename_i hds
      step with sat_add_spec g wd.gas_limit as ⟨g1, hg1⟩
      step as ⟨j1, hj1⟩
      apply WP.spec_mono (report_gas_loop_spec w s g1 j1 (by scalar_tac))
      intro r hr
      rw [hr, hg1, hj1]
      have : (workDigest wd).service == s.val := by simp [workDigest, hds]
      simp only [List.filter_cons, this, ↓reduceIte, List.map_cons, List.sum_cons]
      simp only [workDigest]; omega
    · rename_i hds
      step as ⟨j1, hj1⟩
      apply WP.spec_mono (report_gas_loop_spec w s g j1 (by scalar_tac))
      intro r hr
      rw [hr, hj1]
      have : ((workDigest wd).service == s.val) = false := by
        simp only [workDigest, beq_eq_false_iff_ne, ne_eq]; exact fun e => hds (UScalar.eq_of_val_eq e)
      simp only [List.filter_cons, this, Bool.false_eq_true, ↓reduceIte]
  · simp only [WP.spec_ok]
    simp [List.drop_eq_nil_of_le (show w.digests.val.length ≤ j.val by scalar_tac)]; scalar_tac
termination_by w.digests.length - j.val
decreasing_by all_goals scalar_decr_tac

theorem report_gas_spec (w : jam_codec.WorkReport) (s : U32) (g : U64) :
    psi_a.report_gas w s g ⦃ r => r.val = min (g.val + dgas (workReport w) s.val) (2 ^ 64 - 1) ⦄ := by
  unfold psi_a.report_gas
  apply WP.spec_mono (report_gas_loop_spec w s g 0#usize (by simp))
  intro r hr; simpa [dgas, workReport] using hr

theorem acc_gas_loop1_spec (r : Slice jam_codec.WorkReport) (s : U32) (g : U64) (i : Usize)
    (hi : i.val ≤ r.length) :
    psi_a.acc_gas_loop1 r s g i ⦃ x =>
      x.val = min (g.val + (((r.val.drop i.val).map workReport).map (dgas · s.val)).sum) (2 ^ 64 - 1) ⦄ := by
  unfold psi_a.acc_gas_loop1
  simp only []
  split
  · have hlt : i.val < r.val.length := by scalar_tac
    step as ⟨wr, hwr⟩
    have hdrop : (r.val.drop i.val).map workReport = workReport wr :: (r.val.drop (i.val + 1)).map workReport := by
      rw [List.drop_eq_getElem_cons hlt, ← hwr]; rfl
    rw [hdrop]
    step with report_gas_spec wr s g as ⟨g1, hg1⟩
    step as ⟨i2, hi2⟩
    apply WP.spec_mono (acc_gas_loop1_spec r s g1 i2 (by scalar_tac))
    intro x hx
    rw [hx, hg1, hi2]
    simp only [List.map_cons, List.sum_cons]; omega
  · simp only [WP.spec_ok]
    simp [List.drop_eq_nil_of_le (show r.val.length ≤ i.val by scalar_tac)]; scalar_tac
termination_by r.length - i.val
decreasing_by all_goals scalar_decr_tac

theorem sum_flatMap_dgas (r : List JAM.WorkReport) (s : Nat) :
    (r.flatMap fun w => (w.digests.filter (·.service == s)).map (·.gasLimit)).sum = (r.map (dgas · s)).sum := by
  induction r with
  | nil => rfl
  | cons w ws ih => simp [List.flatMap_cons, List.sum_append, ih, dgas]

/-- **Δ₁'s gas**: $\min(\mathbf{f}[s] + \sum \mathbf{t}_g + \sum \mathbf{d}_g, 2^{64} - 1)$. -/
theorem acc_gas_spec (t : Slice jam_work.DeferredTransfer) (r : Slice jam_codec.WorkReport)
    (f : jam_collections.SortedMap U32 U64) (s : U32) (hf : MapInv u32Nat f) :
    psi_a.acc_gas t r f s ⦃ g =>
      g.val = min (Spec.Acc.accGas (t.val.map transferOf) (r.val.map workReport)
        (sortedMap u32Nat (·.val) f) s.val) (2 ^ 64 - 1) ⦄ := by
  unfold psi_a.acc_gas
  step with free_gas_spec f s hf as ⟨g0, hg0⟩
  step with acc_gas_loop0_spec t s g0 0#usize (by simp) as ⟨g1, hg1⟩
  apply WP.spec_mono (acc_gas_loop1_spec r s g1 0#usize (by simp))
  intro x hx
  rw [hx, hg1, hg0]
  unfold Spec.Acc.accGas
  rw [sum_flatMap_dgas]
  simp only [UScalar.ofNatCore_val_eq, List.drop_zero, xgas]
  have := g0.hBounds
  omega

/-! ## Δ₁: inputs -/

/-- jam-lean's operand tuple of digest `d` of report `w`. -/
abbrev operandJ (w : JAM.WorkReport) (d : JAM.WorkDigest) : JAM.AccumulateInput :=
  JAM.AccumulateInput.operand
    { packageHash := w.spec.packageHash, segmentRoot := w.spec.segmentRoot,
      authorizer := w.authorizerHash, payloadHash := d.payloadHash, gasLimit := d.gasLimit,
      authTrace := w.authTrace, result := d.result }

theorem operand_of_spec (w : jam_codec.WorkReport) (d : jam_codec.WorkDigest) :
    psi_a.operand_of w d ⦃ x => inputOf x = operandJ (workReport w) (workDigest d) ⦄ := by
  unfold psi_a.operand_of
  step with copy_bytes_spec (alloc.vec.Vec.deref w.auth_trace) as ⟨v, hv⟩
  step with Refines.JamAccumulate.Queue.clone_result_spec d.result as ⟨wr, hwr⟩
  simp only [inputOf, operandOf, operandJ, workReport, workDigest, availabilitySpec, hwr]
  have : vblob v = vblob w.auth_trace := by simp [vblob, bytes, hv, alloc.vec.Vec.deref]
  rw [this]

theorem acc_inputs_loop0_spec (t : Slice jam_work.DeferredTransfer) (s : U32)
    (v : alloc.vec.Vec jam_work.AccumulateInput) (k : Usize) (hk : k.val ≤ t.length) (hv : v.length ≤ k.val) :
    psi_a.acc_inputs_loop0 t s v k ⦃ r =>
      r.val.map inputOf = v.val.map inputOf ++
        (((t.val.drop k.val).map transferOf).filter (·.dest == s.val)).map JAM.AccumulateInput.transfer ∧
      r.length ≤ t.length ⦄ := by
  unfold psi_a.acc_inputs_loop0
  simp only []
  split
  · have hlt : k.val < t.val.length := by scalar_tac
    step as ⟨dt, hdt⟩
    have hdrop : (t.val.drop k.val).map transferOf = transferOf dt :: (t.val.drop (k.val + 1)).map transferOf := by
      rw [List.drop_eq_getElem_cons hlt, ← hdt]; rfl
    rw [hdrop]
    split
    · rename_i hds
      have hcl : jam_work.DeferredTransfer.Insts.CoreCloneClone.clone dt = ok dt := cloneId_transfer dt
      rw [hcl]; simp only [bind_ok]
      step with alloc.vec.Vec.push_spec v (jam_work.AccumulateInput.Transfer dt) (by scalar_tac) as ⟨v1, hv1⟩
      step as ⟨k1, hk1⟩
      apply WP.spec_mono (acc_inputs_loop0_spec t s v1 k1 (by scalar_tac) (by simp [alloc.vec.Vec.length, hv1]; scalar_tac))
      intro r hr
      refine ⟨?_, hr.2⟩
      rw [hr.1, hv1, hk1]
      have : (transferOf dt).dest == s.val := by simp [transferOf, hds]
      simp [List.filter_cons, this, inputOf]
    · rename_i hds
      step as ⟨k1, hk1⟩
      apply WP.spec_mono (acc_inputs_loop0_spec t s v k1 (by scalar_tac) (by scalar_tac))
      intro r hr
      refine ⟨?_, hr.2⟩
      rw [hr.1, hk1]
      have : ((transferOf dt).dest == s.val) = false := by
        simp only [transferOf, beq_eq_false_iff_ne, ne_eq]; exact fun e => hds (UScalar.eq_of_val_eq e)
      simp [List.filter_cons, this]
  · simp only [WP.spec_ok]
    refine ⟨by simp [List.drop_eq_nil_of_le (show t.val.length ≤ k.val by scalar_tac)], by scalar_tac⟩
termination_by t.length - k.val
decreasing_by all_goals scalar_decr_tac

theorem report_inputs_loop_spec (w : jam_codec.WorkReport) (s : U32)
    (v : alloc.vec.Vec jam_work.AccumulateInput) (j : Usize) (hj : j.val ≤ w.digests.length)
    (hv : v.length + (w.digests.length - j.val) ≤ Usize.max) :
    psi_a.report_inputs_loop w s v j ⦃ r =>
      r.val.map inputOf = v.val.map inputOf ++
        ((((w.digests.val.drop j.val).map workDigest).filter (·.service == s.val)).map
          (operandJ (workReport w))) ∧
      r.length ≤ v.length + (w.digests.length - j.val) ⦄ := by
  unfold psi_a.report_inputs_loop
  simp only []
  split
  · have hlt : j.val < w.digests.val.length := by scalar_tac
    step as ⟨wd, hwd⟩
    have hdrop : (w.digests.val.drop j.val).map workDigest =
        workDigest wd :: (w.digests.val.drop (j.val + 1)).map workDigest := by
      rw [List.drop_eq_getElem_cons hlt, hwd]; rfl
    rw [hdrop]
    split
    · rename_i hds
      step with operand_of_spec w wd as ⟨ai, hai⟩
      step with alloc.vec.Vec.push_spec v ai (by scalar_tac) as ⟨v1, hv1⟩
      step as ⟨j1, hj1⟩
      apply WP.spec_mono (report_inputs_loop_spec w s v1 j1 (by scalar_tac)
        (by simp [alloc.vec.Vec.length, hv1]; scalar_tac))
      intro r hr
      refine ⟨?_, by have := hr.2; simp [alloc.vec.Vec.length, hv1] at this; scalar_tac⟩
      rw [hr.1, hv1, hj1]
      have : (workDigest wd).service == s.val := by simp [workDigest, hds]
      simp [List.filter_cons, this, hai]
    · rename_i hds
      step as ⟨j1, hj1⟩
      apply WP.spec_mono (report_inputs_loop_spec w s v j1 (by scalar_tac) (by scalar_tac))
      intro r hr
      refine ⟨?_, by scalar_tac⟩
      rw [hr.1, hj1]
      have : ((workDigest wd).service == s.val) = false := by
        simp only [workDigest, beq_eq_false_iff_ne, ne_eq]; exact fun e => hds (UScalar.eq_of_val_eq e)
      simp [List.filter_cons, this]
  · simp only [WP.spec_ok]
    refine ⟨by simp [List.drop_eq_nil_of_le (show w.digests.val.length ≤ j.val by scalar_tac)], by scalar_tac⟩
termination_by w.digests.length - j.val
decreasing_by all_goals scalar_decr_tac

/-- The number of digests of the reports. -/
def digestCount (r : List jam_codec.WorkReport) : Nat := (r.map (·.digests.val.length)).sum

theorem acc_inputs_loop1_spec (r : Slice jam_codec.WorkReport) (s : U32)
    (v : alloc.vec.Vec jam_work.AccumulateInput) (i : Usize) (hi : i.val ≤ r.length)
    (hv : v.length + digestCount (r.val.drop i.val) ≤ Usize.max) :
    psi_a.acc_inputs_loop1 r s v i ⦃ x =>
      x.val.map inputOf = v.val.map inputOf ++
        ((r.val.drop i.val).map workReport).flatMap (fun w =>
          (w.digests.filter (·.service == s.val)).map (operandJ w)) ⦄ := by
  unfold psi_a.acc_inputs_loop1
  simp only []
  split
  · have hlt : i.val < r.val.length := by scalar_tac
    step as ⟨wr, hwr⟩
    have hdrop' : r.val.drop i.val = wr :: r.val.drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons hlt, ← hwr]
    rw [hdrop'] at hv ⊢
    simp only [digestCount, List.map_cons, List.sum_cons] at hv
    step with report_inputs_loop_spec wr s v 0#usize (by simp) (by simp; scalar_tac) as ⟨v1, hv1, hl1⟩
    step as ⟨i2, hi2⟩
    apply WP.spec_mono (acc_inputs_loop1_spec r s v1 i2 (by scalar_tac)
      (by
        rw [hi2]
        have hl1' : v1.length ≤ v.length + wr.digests.length := by simpa using hl1
        simp only [digestCount, alloc.vec.Vec.length] at hl1' hv ⊢
        have : wr.digests.length = wr.digests.val.length := rfl
        omega))
    intro x hx
    rw [hx, hv1, hi2]
    simp [List.flatMap_cons, workReport]
  · simp only [WP.spec_ok]
    simp [List.drop_eq_nil_of_le (show r.val.length ≤ i.val by scalar_tac)]
termination_by r.length - i.val
decreasing_by all_goals scalar_decr_tac

/-- **Δ₁'s inputs** (`Spec.Acc.accInputs`), when the transfers and digests fit a vector. -/
theorem acc_inputs_spec (t : Slice jam_work.DeferredTransfer) (r : Slice jam_codec.WorkReport) (s : U32)
    (hlen : t.length + digestCount r.val ≤ Usize.max) :
    psi_a.acc_inputs t r s ⦃ v =>
      v.val.map inputOf = Spec.Acc.accInputs (t.val.map transferOf) (r.val.map workReport) s.val ⦄ := by
  unfold psi_a.acc_inputs
  step with acc_inputs_loop0_spec t s (alloc.vec.Vec.new _) 0#usize (by simp) (by simp) as ⟨v, hv, hvl⟩
  apply WP.spec_mono (acc_inputs_loop1_spec r s v 0#usize (by simp) (by simp; scalar_tac))
  intro x hx
  rw [hx, hv]
  simp only [Spec.Acc.accInputs, alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.map_nil, List.nil_append,
    List.drop_zero, List.append_assoc]
  rfl

/-! ## Δ₁ -/

/-- **`acc_one` refines `JAM.accOne`** ($\Delta_1$, GP v0.8.1 eq. `accone`): `psi_a_spec` with the
    inputs `Spec.Acc.accInputs` and the gas $\min(\text{accGas}, 2^{64} - 1)$ (`Spec.Acc.psiA_min`).
    Hypotheses beyond `psi_a_spec`'s: `hf` (the free-gas map ascending) and `hlen` (the transfers and
    digests fit a vector). -/
theorem acc_one_spec {I M T : Type} (invI : invoke.Invoke I M) (memI : jam_pvm.mem.Mem M)
    (inst : jam_hash.Blake2b256 T) (R : M → PVM.Memory → Prop)
    (hinv : InvokeRefinesInv invI R) (hok : MemOK memI R) (hH : HashRefines inst.hash256)
    (h64 : 2 ^ 32 < Usize.max)
    (inv : I) (params : jam_work.Params) (entropy : Std.Array U8 32#usize) (slot : U32)
    (e : ctx.PartialState) (t : Slice jam_work.DeferredTransfer) (r : Slice jam_codec.WorkReport)
    (f : jam_collections.SortedMap U32 U64) (s : U32)
    (he : StateInv e) (hf : MapInv u32Nat f) (hlen : t.length + digestCount r.val ≤ Usize.max)
    (hfit : ∀ a, (accountsOf e.accounts).get? s.val = some a →
      Spec.Acc.BalanceBound (Spec.Acc.creditedState (partialStateOf e) s.val a
        (Spec.Acc.accInputs (t.val.map transferOf) (r.val.map workReport) s.val)).accounts)
    (henv : (JAM.Codec.varSeq JAM.AccumulateInput.encode
      (Spec.Acc.accInputs (t.val.map transferOf) (r.val.map workReport) s.val)).length ≤ Usize.max)
    (hcap : ∀ k a, (accountsOf e.accounts).get? k = some a →
      a.entries.size + min (Spec.Acc.accGas (t.val.map transferOf) (r.val.map workReport)
        (sortedMap u32Nat (·.val) f) s.val) (2 ^ 64 - 1) / 2193 < 2 ^ 64 - 1) :
    psi_a.acc_one invI memI inst inv params entropy slot e t r f s ⦃ x =>
      accOutOf x.1 = JAM.accOne (paramsOf params) (octets32 entropy) slot.val (partialStateOf e)
        (t.val.map transferOf) (r.val.map workReport) (sortedMap u32Nat (·.val) f) s.val ∧
      AccOutInv x.1 ⦄ := by
  unfold psi_a.acc_one
  step with acc_inputs_spec t r s hlen as ⟨v, hv⟩
  step with acc_gas_spec t r f s hf as ⟨g, hg⟩
  apply WP.spec_mono (psi_a_spec invI memI inst R hinv hok hH h64 inv params entropy e slot s g v he
    (by rw [hv]; exact hfit) (by rw [hv]; exact henv) (by rw [hg]; exact hcap))
  intro x hx
  refine ⟨?_, hx.2⟩
  rw [hx.1, hv, hg, Spec.Acc.psiA_min, Spec.Acc.accOne_eq]

end Refines.JamAccumulate.PsiA
