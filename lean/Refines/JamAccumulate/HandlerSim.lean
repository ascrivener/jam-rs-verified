import Refines.JamAccumulate.Handler
import Refines.JamAccumulate.InvokeInv
import Spec.JamAccumulate.DispatchGas
import Bridge.JamAccSize
import JAM.Theorems.HostGas
import Refines.JamHash.Blake2b

/-! # The accumulate handler refines jam-lean's `accHostFn` under the handler invariant

* `HInv env h g`: the invariant of a handler state `h` at gas `g`;
* `accHandlerFn env`: jam-lean's `accHostFn env` lifted to Rust handler states (the new state is the
  unique one with the same environment whose context bridges to jam-lean's new context);
* `acc_handler_refines`: the Rust handler meets `HostRefinesWithInv` for `accHandlerFn env`;
* `accHandlerFn_gasNonIncreasing`;
* `HInv_example`: `HInv` holds of a concrete handler state, so `acc_handler_refines` is not vacuous. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamAccumulate

open jam_accumulate Bridge Bridge.Pvm Bridge.Acc Bridge.JamCollections Refines.JamCollections Bridge.Account

theorem usize_max_64 (h64 : 2 ^ 32 < Usize.max) : Usize.max = 2 ^ 64 - 1 := by
  have : Usize.max = 2 ^ System.Platform.numBits - 1 := by simp [Usize.max, Usize.numBits]
  rcases System.Platform.numBits_eq with h | h <;> rw [h] at this <;> omega

/-- A memory instance on jam-lean's own memory, with the representation relation `=`. It is used only
    to show that the handler's next state exists (`accHandlerFn_exists`); no claim is about it. -/
def ghostMem : jam_pvm.mem.Mem PVM.Memory where
  read μ a := ok ⟨(μ.read a.val).toBitVec⟩
  write μ a v := ok (μ.write a.val (byte v))
  readable μ a := ok (μ.readable a.val)
  writable μ a := ok (μ.writable a.val)
  set_page μ a p := ok (μ.setPages (a.val / 4096) 1 (permOf p))
  count_writable_pages μ a b :=
    ok ⟨BitVec.ofNat 64 ((List.range (b.val - a.val)).countP fun k => μ.pages.get? (a.val + k) == some .write)⟩

theorem ghostMem_ok : MemOK ghostMem (· = ·) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro m μ a rfl
    simp only [ghostMem, WP.spec_ok, byte]
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat']
    show (m.read a.val).toBitVec.toNat % 2 ^ 8 = _
    exact Nat.mod_eq_of_lt (UInt8.toNat_lt _)
  · rintro m μ a rfl; simp [ghostMem]
  · rintro m μ a rfl; simp [ghostMem]
  · rintro m μ a v rfl; simp [ghostMem]
  · rintro m μ a p rfl; simp [ghostMem]
  · rintro m μ a b rfl hb
    simp only [ghostMem, WP.spec_ok]
    have hle : ((List.range (b.val - a.val)).countP fun k => m.pages.get? (a.val + k) == some .write) <
        2 ^ 64 := by
      have := List.countP_le_length (p := fun k => m.pages.get? (a.val + k) == some .write)
        (l := List.range (b.val - a.val))
      simp only [List.length_range] at this; omega
    show (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hle

/-- The handler invariant at gas `g`: the environment is `env` (with its encoded inputs fitting
    `usize`); the context's invariants, $x_s$ an account, `BalanceBound` of both dimensions; the
    deferred transfers and provisions within what the remaining gas could still pay for; and each
    account's storage entries below `usize::MAX` by what the remaining gas could still add. -/
def HInv {Hs : Type} (env : JAM.AccEnv) (h : handler.AccHandler Hs) (g : Nat) : Prop :=
  envOf h.env = env ∧ EnvInv h.env ∧ CtxInv h.ctx ∧ SelfInv h.ctx.x ∧
  Spec.Acc.BalanceBound (ctxOf h.ctx).1.state.accounts ∧ Spec.Acc.BalanceBound (ctxOf h.ctx).2.state.accounts ∧
  575 * (ctxOf h.ctx).1.xfers.length + 3980 * (ctxOf h.ctx).1.provisions.size + g ≤ 2 ^ 64 - 1 ∧
  ∀ k a, (ctxOf h.ctx).1.state.accounts.get? k = some a → a.entries.size + g / 2193 < 2 ^ 64 - 1

open Classical in
/-- `accHostFn env` on Rust handler states. -/
noncomputable def accHandlerFn {Hs : Type} (env : JAM.AccEnv) : PVM.HostFn (handler.AccHandler Hs) :=
  fun n gas ω μ h =>
    let o := JAM.accHostFn env n gas ω μ (ctxOf h.ctx)
    { status := o.status, gas := o.gas, regs := o.regs, mem := o.mem,
      ctx := if hex : ∃ h' : handler.AccHandler Hs, h'.env = h.env ∧ ctxOf h'.ctx = o.ctx ∧ CtxInv h'.ctx
        then Classical.choose hex else h }

theorem accHandlerFn_gasNonIncreasing {Hs : Type} (env : JAM.AccEnv) :
    (accHandlerFn (Hs := Hs) env).GasNonIncreasing :=
  fun n g ω μ h => JAM.accHostFn_gasNonIncreasing env n g ω μ (ctxOf h.ctx)

/-- Two handler states with the same environment and bridged context are equal. -/
theorem handler_ext {Hs : Type} (a b : handler.AccHandler Hs) (he : a.env = b.env)
    (ha : CtxInv a.ctx) (hb : CtxInv b.ctx) (hc : ctxOf a.ctx = ctxOf b.ctx) : a = b := by
  obtain ⟨e1, c1, u1⟩ := a
  obtain ⟨e2, c2, u2⟩ := b
  simp only at he ha hb hc
  have := ctxOf_injective c1 c2 ha hb hc
  subst he this
  rfl

/-- `accHandlerFn`'s next state, when one exists, is that state. -/
theorem accHandlerFn_ctx {Hs : Type} (env : JAM.AccEnv) (n : Nat) (gas : UInt64) (ω : PVM.Regs)
    (μ : PVM.Memory) (h h' : handler.AccHandler Hs) (he : h'.env = h.env)
    (hc : ctxOf h'.ctx = (JAM.accHostFn env n gas ω μ (ctxOf h.ctx)).ctx) (hi : CtxInv h'.ctx) :
    (accHandlerFn env n gas ω μ h).ctx = h' := by
  have hex : ∃ h'' : handler.AccHandler Hs, h''.env = h.env ∧
      ctxOf h''.ctx = (JAM.accHostFn env n gas ω μ (ctxOf h.ctx)).ctx ∧ CtxInv h''.ctx := ⟨h', he, hc, hi⟩
  simp only [accHandlerFn, dif_pos hex]
  obtain ⟨e1, e2, e3⟩ := Classical.choose_spec hex
  exact handler_ext _ _ (e1.trans he.symm) e3 hi (e2.trans hc.symm)

/-- An entry of an ascending map is what the bridged map holds at its key. -/
theorem sortedMap_getElem?_of_mem {V V' : Type} (bv : V → V') (m : jam_collections.SortedMap U32 V)
    (hm : MapInv u32Nat m) (e : jam_collections.Entry U32 V) (he : e ∈ m.val) :
    (sortedMap u32Nat bv m)[e.key.val]? = some (bv e.value) := by
  have hdist : (m.val.map (entry u32Nat bv)).Pairwise (fun a b => ¬ compare a.1 b.1 = .eq) := by
    unfold MapInv Spec.Collections.Asc at hm
    rw [List.pairwise_map] at hm ⊢
    exact hm.imp (fun h => by simp only [entry] at *; rw [h]; simp)
  have := Std.ExtTreeMap.getElem?_ofList_of_mem (cmp := compare) (k := u32Nat e.key) (k' := u32Nat e.key)
    (Nat.compare_eq_eq.mpr rfl) hdist (List.mem_map.mpr ⟨e, he, rfl⟩)
  simp only [sortedMap]
  rw [show e.key.val = u32Nat e.key from rfl, this]

/-- The handler invariant gives the host functions' preconditions. -/
theorem dpre_of_hinv {Hs : Type} (env : JAM.AccEnv) (h : handler.AccHandler Hs) (g : Nat)
    (hi : HInv env h g) (h64 : 2 ^ 32 < Usize.max) : DPre h.env h.ctx := by
  obtain ⟨_, hei, hc, hself, hbal, _, hl, hent⟩ := hi
  have hU := usize_max_64 h64
  refine ⟨hei, hc, hself, hbal, ⟨?_, modified_cap h.ctx.x hc.1 h64⟩, ?_, ?_⟩
  · intro e he
    have hg := sortedMap_getElem?_of_mem accountOf h.ctx.x.state.accounts hc.1.1.1.1 e he
    have hk := hent e.key.val (accountOf e.value) (by
      rw [Std.ExtTreeMap.get?_eq_getElem?]; exact hg)
    have hai : AcctInv e.value := hc.1.1.1.2 e he
    have hsz : (accountOf e.value).entries.size = e.value.entries.val.length :=
      sortedMap_size key27 bytes e.value.entries hai.1
    omega
  · have : (ctxOf h.ctx).1.xfers.length = h.ctx.x.xfers.val.length := by
      simp [ctxOf, implicationsOf]
    omega
  · have : (ctxOf h.ctx).1.provisions.size = h.ctx.x.provisions.val.length :=
      sortedSet_size provOf h.ctx.x.provisions hc.1.2.1
    omega

/-- **The Rust accumulate handler refines `accHandlerFn env` under `HInv env`** (the contract
    `HostRefinesWithInv` of #147, for any memory meeting `MemOK`). -/
theorem acc_handler_refines {Hs M : Type} (hs : jam_hash.Blake2b256 Hs) (hH : HashRefines hs.hash256)
    (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop) (hok : MemOK inst R)
    (env : JAM.AccEnv) (h64 : 2 ^ 32 < Usize.max) :
    HostRefinesWithInv (handler.AccHandler.Insts.Jam_pvmPsi_hHost hs inst) R (HInv env) (accHandlerFn env) := by
  intro x n g regs m μ hx hR
  have hd := dpre_of_hinv env x g.val hx h64
  obtain ⟨henv, hei, hc, hself, hbal, hbaly, hl, hent⟩ := hx
  simp only [handler.AccHandler.Insts.Jam_pvmPsi_hHost, handler.AccHandler.Insts.Jam_pvmPsi_hHost.call]
  step with dispatch_spec hs hH inst R hok x.env x.ctx hd n g regs m μ hR h64 as ⟨p, c', regs', m', hD, hc'⟩
  obtain ⟨d1, d2, d3, d4, d5⟩ := hD
  have hg : (UInt64.ofNat g.val).toNat = g.val := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by scalar_tac)
  generalize ho : JAM.AccHost.dispatch (envOf x.env) n.val g.val (regsOf regs) μ (ctxOf x.ctx) = o at d1 d2 d3 d4 d5
  have hf : JAM.accHostFn env n.val (UInt64.ofNat g.val) (regsOf regs) μ (ctxOf x.ctx) =
      ⟨o.status, UInt64.ofNat o.gas, o.regs, o.mem, o.ctx⟩ := by
    rw [Spec.Acc.accHostFn_eq, hg, ← henv, ho]
  have hog : o.gas ≤ g.val := by
    rw [← ho]; exact Spec.Acc.dispatch_gas_le _ _ _ _ _ _
  have hgo : (UInt64.ofNat o.gas).toNat = o.gas := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by scalar_tac)
  have hfx : ∀ q, accHandlerFn (Hs := Hs) env n.val (UInt64.ofNat g.val) (regsOf regs) μ x = q →
      q.status = o.status ∧ q.gas = UInt64.ofNat o.gas ∧ q.regs = o.regs ∧ q.mem = o.mem := by
    rintro q rfl; simp [accHandlerFn, hf]
  obtain ⟨f1, f2, f3, f4⟩ := hfx _ rfl
  have hctx : (accHandlerFn (Hs := Hs) env n.val (UInt64.ofNat g.val) (regsOf regs) μ x).ctx = { x with ctx := c' } :=
    accHandlerFn_ctx env n.val _ _ μ x { x with ctx := c' } rfl (by rw [hf]; exact d3) hc'
  refine ⟨by rw [f1]; exact d1, by rw [f2, hgo]; exact d2, hctx.symm, by rw [f3]; exact d4,
    by rw [f4]; exact d5, ?_⟩
  -- the invariant at every gas up to the remaining gas
  intro g' hg'
  have hs0 : ((ctxOf x.ctx).1.state.accounts.get? (ctxOf x.ctx).1.id).isSome := hself
  have hk := Spec.Acc.dispatch_keeps (envOf x.env) n.val g.val (regsOf regs) μ (ctxOf x.ctx) hs0
  have hy := Spec.Acc.dispatch_y (envOf x.env) n.val g.val (regsOf regs) μ (ctxOf x.ctx)
  have hls := Spec.Acc.dispatch_lists (envOf x.env) n.val g.val (regsOf regs) μ (ctxOf x.ctx)
  rw [ho] at hk hy hls
  have hc1 : (ctxOf c').1 = o.ctx.1 := congrArg Prod.fst d3
  have hc2 : (ctxOf c').2 = o.ctx.2 := congrArg Prod.snd d3
  obtain ⟨hsx, hbx⟩ := keeps_of_agree x.ctx c' o.ctx.1 (Or.inr hc1) hk hbal
  have hgp : g' ≤ o.gas := by rw [← d2]; exact hg'
  refine ⟨henv, hei, hc', hsx, hbx, ?_, ?_, ?_⟩
  · show Spec.Acc.BalanceBound (ctxOf c').2.state.accounts
    rw [hc2]
    rcases hy with h | h <;> rw [h]
    · exact hbaly
    · exact hbal
  · show 575 * (ctxOf c').1.xfers.length + 3980 * (ctxOf c').1.provisions.size + g' ≤ 2 ^ 64 - 1
    rw [hc1]; omega
  · intro k a' hka
    show a'.entries.size + g' / 2193 < 2 ^ 64 - 1
    have hka' : o.ctx.1.state.accounts.get? k = some a' := by rw [← hc1]; exact hka
    have he := Spec.Acc.dispatch_entries (envOf x.env) n.val g.val (regsOf regs) μ (ctxOf x.ctx) k a'
      (by rw [ho]; exact hka')
    rw [ho] at he
    have hdiv : g' / 2193 ≤ o.gas / 2193 := Nat.div_le_div_right hgp
    have hgv : g.val < 2 ^ 64 := by scalar_tac
    revert he
    cases hprev : (ctxOf x.ctx).1.state.accounts.get? k with
    | none => intro he; dsimp only at he; omega
    | some a => intro he; dsimp only at he; have := hent k a hprev; omega

theorem regsOf_surj (ω : PVM.Regs) : ∃ r : Std.Array U64 13#usize, regsOf r = ω := by
  refine ⟨Std.Array.make 13#usize (ω.toList.map (fun v => (⟨v.toBitVec⟩ : U64))) (by simp), ?_⟩
  apply Vector.ext
  intro i hi
  simp [regsOf, Vector.getElem_mk, Std.Array.make]
  show UInt64.ofNat (ω[i]).toBitVec.toNat = ω[i]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (UInt64.toNat_lt _)

/-- `HInv` is downward-closed in the gas. -/
theorem HInv_mono {Hs : Type} {env : JAM.AccEnv} {h : handler.AccHandler Hs} {g g' : Nat}
    (hi : HInv env h g) (hg : g' ≤ g) : HInv env h g' := by
  obtain ⟨a, b, c, d, e, f, hl, hent⟩ := hi
  refine ⟨a, b, c, d, e, f, by omega, fun k x hk => ?_⟩
  have := hent k x hk
  have : g' / 2193 ≤ g / 2193 := Nat.div_le_div_right hg
  omega

/-- **The handler steps as jam-lean's `accHostFn env`** under `HInv env`: the body of #147's (and
    `Spec.Pvm.StepSim`'s, gas-indexed) step simulation for `accHandlerFn env`, `accHostFn env` and
    `π h := ctxOf h.ctx`. -/
theorem acc_handler_step {Hs : Type} (hs : jam_hash.Blake2b256 Hs) (hH : HashRefines hs.hash256)
    (env : JAM.AccEnv) (h64 : 2 ^ 32 < Usize.max) :
    ∀ n gas ω μ (h : handler.AccHandler Hs), HInv env h gas.toNat →
      (accHandlerFn env n gas ω μ h).status = (JAM.accHostFn env n gas ω μ (ctxOf h.ctx)).status ∧
      (accHandlerFn env n gas ω μ h).gas = (JAM.accHostFn env n gas ω μ (ctxOf h.ctx)).gas ∧
      (accHandlerFn env n gas ω μ h).regs = (JAM.accHostFn env n gas ω μ (ctxOf h.ctx)).regs ∧
      (accHandlerFn env n gas ω μ h).mem = (JAM.accHostFn env n gas ω μ (ctxOf h.ctx)).mem ∧
      ctxOf (accHandlerFn env n gas ω μ h).ctx.ctx = (JAM.accHostFn env n gas ω μ (ctxOf h.ctx)).ctx ∧
      ∀ g' ≤ (accHandlerFn env n gas ω μ h).gas.toNat, HInv env (accHandlerFn env n gas ω μ h).ctx g' := by
  intro n gas ω μ h hI
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  have hgas : (accHandlerFn (Hs := Hs) env n gas ω μ h).gas.toNat ≤ gas.toNat :=
    accHandlerFn_gasNonIncreasing env n gas ω μ h
  by_cases hn : n < 2 ^ 64
  · -- run the Rust handler on jam-lean's own memory to obtain the next state
    obtain ⟨regs, hregs⟩ := regsOf_surj ω
    let N : U64 := ⟨BitVec.ofNat 64 n⟩
    let G : U64 := ⟨gas.toBitVec⟩
    have hN : N.val = n := by show (BitVec.ofNat 64 n).toNat = n; simp; omega
    have hG : G.val = gas.toNat := rfl
    have hGo : UInt64.ofNat G.val = gas := by rw [hG]; simp
    have hI' : HInv env h G.val := by rw [hG]; exact hI
    have hd := dpre_of_hinv env h G.val hI' h64
    obtain ⟨⟨p, c', regs', m'⟩, ⟨d1, d2, d3, d4, d5⟩, hc'⟩ := WP.spec_exists
      (dispatch_spec hs hH ghostMem (· = ·) ghostMem_ok h.env h.ctx hd N G regs μ μ rfl h64)
    obtain ⟨r, r1, r2, r3, r4, r5, r6⟩ := WP.spec_exists
      (acc_handler_refines hs hH ghostMem (· = ·) ghostMem_ok env h64 h N G regs μ μ hI' rfl)
    simp only [hN, hGo, hregs] at r2 r3
    have henv := hI.1
    have hf : JAM.accHostFn env n gas ω μ (ctxOf h.ctx) =
        ⟨(JAM.AccHost.dispatch (envOf h.env) n gas.toNat ω μ (ctxOf h.ctx)).status,
         UInt64.ofNat (JAM.AccHost.dispatch (envOf h.env) n gas.toNat ω μ (ctxOf h.ctx)).gas,
         (JAM.AccHost.dispatch (envOf h.env) n gas.toNat ω μ (ctxOf h.ctx)).regs,
         (JAM.AccHost.dispatch (envOf h.env) n gas.toNat ω μ (ctxOf h.ctx)).mem,
         (JAM.AccHost.dispatch (envOf h.env) n gas.toNat ω μ (ctxOf h.ctx)).ctx⟩ := by
      rw [Spec.Acc.accHostFn_eq, ← henv]
    rw [hN, hG, hregs] at d3
    have hctx := accHandlerFn_ctx env n gas ω μ h { h with ctx := c' } rfl (by rw [hf]; exact d3) hc'
    refine ⟨by rw [hctx, hf]; exact d3, ?_⟩
    intro g' hg'
    rw [← r3]
    exact r6 g' (by rw [r2]; exact hg')
  · -- an id beyond `u64`: unknown, the context is kept
    have hnot : n ∉ [0, 1, 2, 3, 4, 5, 6, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    have hcx : (JAM.accHostFn env n gas ω μ (ctxOf h.ctx)).ctx = ctxOf h.ctx := by
      rw [Spec.Acc.accHostFn_eq, Spec.Acc.dispatch_other _ _ _ _ _ _ hnot]
      split <;> rfl
    have hctx := accHandlerFn_ctx env n gas ω μ h h rfl (by rw [hcx]) hI.2.2.1
    refine ⟨by rw [hctx, hcx], ?_⟩
    intro g' hg'
    rw [hctx]
    exact HInv_mono hI (Nat.le_trans hg' hgas)

/-- The handler at the model hasher and the page memory (a witness: `hH` and `MemOK` are met). -/
theorem acc_handler_model (env : JAM.AccEnv) (h64 : 2 ^ 32 < Usize.max) :
    HostRefinesWithInv (handler.AccHandler.Insts.Jam_pvmPsi_hHost Refines.JamAccount.modelHasher
      jam_pvm.memory.Memory.Insts.Jam_pvmMemMem) memRel (HInv env) (accHandlerFn env) :=
  acc_handler_refines _ hashRefines_model _ memRel Refines.JamPvm.memory_memOK env h64


/-- `acc_handler_model` with the proved `jam_hash::Blake2b` in place of jam-lean's Blake2b: the
    Blake2b-256 hypothesis is discharged by `Refines.JamHash.Blake2b.blake2b_hashRefines`. -/
theorem acc_handler_blake2b (env : JAM.AccEnv) (h64 : 2 ^ 32 < Usize.max) :
    HostRefinesWithInv (handler.AccHandler.Insts.Jam_pvmPsi_hHost jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256
      jam_pvm.memory.Memory.Insts.Jam_pvmMemMem) memRel (HInv env) (accHandlerFn env) :=
  acc_handler_refines _ Refines.JamHash.Blake2b.blake2b_hashRefines _ memRel Refines.JamPvm.memory_memOK env h64
private def vnil {α : Type} : alloc.vec.Vec α := alloc.vec.Vec.from [] (by simp)
private def z32 : Array U8 32#usize := Array.repeat 32#usize 0#u8

/-- A zero account with no storage. -/
def exAccount : jam_account.ServiceAccount :=
  { entries := vnil, preimages := vnil, items := 0#u32, octets := 0#u64, gratis := 0#u64,
    code_hash := z32, balance := 0#u64, supervisor := 0#u32, supervisor_created := 0#u32,
    supervisor_balance := 0#u64, min_acc_gas := 0#u64, min_memo_gas := 0#u64, created := 0#u32,
    last_acc := 0#u32, parent := 0#u32 }

/-- Service 0 accumulating alone, with one zero account and nothing else. -/
def exImpl : ctx.Implications :=
  { id := 0#u32,
    state := { accounts := alloc.vec.Vec.from [⟨0#u32, exAccount⟩] (by simp; scalar_tac), staging := vnil, auth_queue := vnil,
               manager := 0#u32, assigners := vnil, delegator := 0#u32, registrar := 0#u32,
               always_acc := vnil },
    next_free := 0#u32, xfers := vnil, yield_ := none, provisions := vnil, modified := vnil }

def exParams : jam_work.Params :=
  ⟨0#u64, 0#u64, 0#u64, 0#u32, 0#u32, 0#u32, 0#u64, 0#u64, 0#u64, 0#u64, 0#u32, 0#u32, 0#u32, 0#u32,
   0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32⟩

/-- A handler state: the context above, no inputs, no code. -/
def exHandler (Hs : Type) : handler.AccHandler Hs :=
  { env := { params := exParams, slot := 0#u32, entropy := z32, inputs := vnil, code := vnil },
    ctx := { x := exImpl, y := exImpl }, hasher := ⟨⟩ }

/-- `HInv` is satisfiable, at every gas below `2^64`: `acc_handler_refines` is not vacuous. -/
theorem HInv_example (Hs : Type) (g : Nat) (hg : g < 2 ^ 64) :
    HInv (envOf (exHandler Hs).env) (exHandler Hs) g := by
  have hm : accountsOf exImpl.state.accounts = (∅ : JAM.Accounts).insert 0 (accountOf exAccount) := by
    simp [accountsOf, sortedMap, exImpl, Std.ExtTreeMap.ofList_singleton, entry, u32Nat]
  have ht : Spec.Acc.total (accountsOf exImpl.state.accounts) = 0 := by
    have := Spec.Acc.total_insert (∅ : JAM.Accounts) 0 (accountOf exAccount)
    rw [← hm] at this
    have h0 : Spec.Acc.total (∅ : JAM.Accounts) = 0 := by
      simp only [Spec.Acc.total, (Std.ExtTreeMap.toList_eq_nil_iff).2 rfl]; rfl
    have hw : Spec.Acc.weight (accountOf exAccount) = 0 := by simp [Spec.Acc.weight, accountOf, exAccount]
    simp only [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_empty] at this
    omega
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [EnvInv, exHandler, vnil, JAM.Codec.varSeq]
    have : (JAM.Codec.nat 0).length = 1 := by decide
    rw [this]; scalar_tac
  · simp [CtxInv, ImplInv, StateInv, AccountsInv, MapInv, SetInv, AcctInv, exHandler, exImpl, exAccount, vnil,
      Spec.Collections.Asc]
  · simp only [SelfInv, exHandler, implicationsOf, partialStateOf]
    rw [hm]; simp [exImpl]
  · simp only [Spec.Acc.BalanceBound, exHandler, ctxOf, implicationsOf, partialStateOf]; rw [ht]; omega
  · simp only [Spec.Acc.BalanceBound, exHandler, ctxOf, implicationsOf, partialStateOf]; rw [ht]; omega
  · simp [exHandler, exImpl, ctxOf, implicationsOf, vnil, sortedSet, Std.ExtTreeSet.ofList_nil]; omega
  · simp only [exHandler, ctxOf, implicationsOf, partialStateOf]
    rw [hm]
    intro k a h
    simp [Std.ExtTreeMap.getElem?_insert] at h
    obtain ⟨-, rfl⟩ := h
    simp [accountOf, exAccount, vnil, sortedMap, Std.ExtTreeMap.ofList_nil]; omega

end Refines.JamAccumulate
