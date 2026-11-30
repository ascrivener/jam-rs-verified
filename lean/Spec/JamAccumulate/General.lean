import JAM.Accumulate

/-! # Characterisations of jam-lean's general host functions (GP v0.8.1 Appendix B)

The refinement proofs in `Refines/JamAccumulate/` use only the lemmas here, never jam-lean's
definitions in `JAM/Host/General.lean` directly. Each lemma restates a definition as the paper
writes it. -/

namespace Spec.Acc

open JAM PVM

/-- $\mathcal{G}(L, \ell) = \lceil L \ell / 1024 \rceil$. -/
theorem memGas_eq (L l : Nat) : memGas L l = (L * l + 1023) / 1024 := rfl

/-- $\mathbb{N}_{a \dots + n} \subseteq \mathbb{V}_\mu$, page by page. -/
theorem rangeReadable_eq (μ : Memory) (a n : Nat) :
    μ.rangeReadable a n = (n == 0 || (a + n ≤ 2 ^ 32 &&
      (List.range ((a + n - 1) / pageSize + 1 - a / pageSize)).all
        fun k => μ.readable ((a / pageSize + k) * pageSize))) := rfl

/-- $\mathbb{N}_{a \dots + n} \subseteq \mathbb{V}^\ast_\mu$, page by page. -/
theorem rangeWritable_eq (μ : Memory) (a n : Nat) :
    μ.rangeWritable a n = (n == 0 || (a + n ≤ 2 ^ 32 &&
      (List.range ((a + n - 1) / pageSize + 1 - a / pageSize)).all
        fun k => μ.writable ((a / pageSize + k) * pageSize))) := rfl

/-- The common rules: $\infty$ with all gas consumed and nothing changed if $\varrho < g$, else the body
    on the default result. -/
theorem charged_eq {X : Type} (g gas : Nat) (ω : Regs) (μ : Memory) (x : X)
    (body : HostOut X → HostOut X) :
    charged g gas ω μ x body =
      if gas < g then ⟨.oog, 0, ω, μ, x⟩ else body ⟨.cont, gas - g, ω, μ, x⟩ := rfl

/-- $\mu_{o \dots + n}$ if readable. -/
theorem readMem_eq (μ : Memory) (o n : Nat) :
    AccHost.readMem μ o n = if μ.rangeReadable o n then some (μ.readN o n) else none := rfl

/-- `writeValue` on $\nabla$: ☇. -/
theorem writeValue_error {X : Type} (out : HostOut X) (o f₀ z : Nat) :
    writeValue out (.error ()) o f₀ z = { out with status := .panic } := rfl

/-- `writeValue` on a value $\mathbf{v}$ ($\emptyset$ as `none`): the range check on
    $l = \min(z, |\mathbf{v}| - \min(f_0, |\mathbf{v}|))$, then NONE or $|\mathbf{v}|$ and the write. -/
theorem writeValue_ok {X : Type} (out : HostOut X) (v : Option (List UInt8)) (o f₀ z : Nat) :
    writeValue out (.ok v) o f₀ z =
      let len := match v with | some v => v.length | none => 0
      let f := min f₀ len
      let l := min z (len - f)
      if !out.mem.rangeWritable o l then { out with status := .panic }
      else match v with
        | none => { out with regs := setR7 out.regs Result.NONE }
        | some v => { out with regs := setR7 out.regs v.length,
                                mem := out.mem.writeN o ((v.drop f).take l) } := by
  unfold writeValue; cases v <;> rfl

theorem NONE_eq : Result.NONE = 2 ^ 64 - 1 := rfl

/-- $\Omega_G$. -/
theorem hostGas_eq {X : Type} (gas : Nat) (ω : Regs) (μ : Memory) (x : X) :
    hostGas gas ω μ x = charged 48 gas ω μ x fun out => { out with regs := setR7 ω out.gas } := rfl

/-- The heap bounds. -/
theorem heapBounds_eq (jam : ByteArray) :
    heapBounds jam =
      let rs := match JamBlob.parseStd? jam with
        | some jb => (jb.ro.size, jb.stackSize)
        | none => (0, 0)
      ((2 * zoneSize + roundZone rs.1) / pageSize,
       (2 ^ 32 - 3 * zoneSize - inputSize - roundZone rs.2) / pageSize) := by
  unfold heapBounds; cases JamBlob.parseStd? jam <;> rfl

/-- $\Omega_{\text{♊}}$. -/
theorem hostGrowHeap_eq {X : Type} (gas : Nat) (ω : Regs) (μ : Memory) (jam : ByteArray) (x : X) :
    hostGrowHeap gas ω μ jam x =
      let a := (heapBounds jam).1
      let b := (heapBounds jam).2
      let h := a + (List.range (b - a)).countP fun k => μ.pages.get? (a + k) == some .write
      let w := reg ω 7
      let r7 := if w ≤ h ∨ w > b then h else w
      charged (275 + (r7 - h) * 121) gas ω μ x fun out =>
        { out with regs := setR7 ω r7, mem := μ.setPages a (r7 - a) (some .write) } := rfl

/-- A page is writable exactly when its map entry is W. -/
theorem writable_page (μ : Memory) (p : Nat) :
    μ.writable (p * pageSize) = (μ.pages.get? p == some .write) := by
  simp [Memory.writable, pageSize]

/-- `fetch`'s value in the accumulate context. -/
theorem fetchValue_acc (params : Params) (η : List UInt8) (is : List AccumulateInput) (c a b : Nat) :
    fetchValue { params, entropy := some η, accInputs := some is } c a b =
      if c = 0 then some params.encode
      else if c = 1 then some η
      else if c = 14 then some (Codec.varSeq AccumulateInput.encode is)
      else if c = 15 then (is[a]?).map AccumulateInput.encode
      else none := by
  unfold fetchValue
  rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | c <;> simp
  cases is[a]? <;> rfl

/-- $\Omega_Y$ in the accumulate context. -/
theorem hostFetch_eq {X : Type} (gas : Nat) (ω : Regs) (μ : Memory) (cx : FetchContext) (x : X) :
    hostFetch gas ω μ cx x =
      charged ((Constants.CgasY (if reg ω 10 < 16 then some (reg ω 10) else none)).1 +
          memGas (Constants.CgasY (if reg ω 10 < 16 then some (reg ω 10) else none)).2 (reg ω 9)) gas ω μ x
        fun out => writeValue out (.ok (fetchValue cx (reg ω 10) (reg ω 11) (reg ω 12)))
          (reg ω 7) (reg ω 8) (reg ω 9) := rfl

/-- The named account. -/
theorem namedAccount_eq (self : ServiceAccount) (d : Accounts) (w : Nat) :
    namedAccount self d w = if w = 2 ^ 64 - 1 then some self else d.get? w := rfl

/-- $\Omega_L$. -/
theorem hostLookup_eq {X : Type} (gas : Nat) (ω : Regs) (μ : Memory) (self : ServiceAccount)
    (d : Accounts) (x : X) :
    hostLookup gas ω μ self d x =
      charged (600 + memGas 248 (reg ω 11)) gas ω μ x fun out =>
        writeValue out (if !μ.rangeReadable (reg ω 8) 32 then .error ()
          else .ok ((namedAccount self d (reg ω 7)).bind fun a => a.preimages.get? (μ.readN (reg ω 8) 32)))
          (reg ω 9) (reg ω 10) (reg ω 11) := rfl

/-- $\Omega_R$. -/
theorem hostRead_eq {X : Type} (gas : Nat) (ω : Regs) (μ : Memory) (self : ServiceAccount)
    (d : Accounts) (x : X) :
    hostRead gas ω μ self d x =
      charged (2407 + memGas 1736 (reg ω 9) + memGas 248 (reg ω 12)) gas ω μ x fun out =>
        writeValue out (if !μ.rangeReadable (reg ω 8) (reg ω 9) then .error ()
          else .ok ((namedAccount self d (reg ω 7)).bind fun a => a.storageGet (μ.readN (reg ω 8) (reg ω 9))))
          (reg ω 10) (reg ω 11) (reg ω 12) := rfl

/-- The octets `info` returns. -/
theorem infoValue_eq (a : ServiceAccount) :
    infoValue a = a.codeHash ++ Codec.fixed 4 a.supervisor ++ Codec.fixed 4 a.supervisorCreated ++
      Codec.fixed 8 a.balance ++ Codec.fixed 8 a.supervisorBalance ++ Codec.fixed 8 a.minBalance ++
      Codec.fixed 8 a.minAccGas ++ Codec.fixed 8 a.minMemoGas ++ Codec.fixed 8 a.octets ++
      Codec.fixed 4 a.items ++ Codec.fixed 8 a.gratis ++ Codec.fixed 4 a.created ++
      Codec.fixed 4 a.lastAcc ++ Codec.fixed 4 a.parent := rfl

/-- $\Omega_I$. -/
theorem hostInfo_eq {X : Type} (gas : Nat) (ω : Regs) (μ : Memory) (self : ServiceAccount)
    (d : Accounts) (x : X) :
    hostInfo gas ω μ self d x =
      charged 703 gas ω μ x fun out =>
        writeValue out (.ok ((namedAccount self d (reg ω 7)).map infoValue)) (reg ω 8) (reg ω 9)
          (reg ω 10) := rfl

/-- $\mathcal{E}_l$ keeps only the low $8l$ bits: $\mathcal{E}_l(x \bmod 2^{8l}) = \mathcal{E}_l(x)$. -/
theorem fixed_mod (l x : Nat) : Codec.fixed l (x % 2 ^ (8 * l)) = Codec.fixed l x := by
  induction l generalizing x with
  | zero => rfl
  | succ l ih =>
    simp only [Codec.fixed, PVM.Num.encodeLE] at ih ⊢
    have hp : 2 ^ (8 * (l + 1)) = 256 * 2 ^ (8 * l) := by
      rw [show 8 * (l + 1) = 8 + 8 * l by omega, Nat.pow_add]
    have h1 : x % 2 ^ (8 * (l + 1)) % 256 = x % 256 := by
      rw [hp]; exact Nat.mod_mod_of_dvd _ ⟨2 ^ (8 * l), rfl⟩
    have h2 : x % 2 ^ (8 * (l + 1)) / 256 = (x / 256) % 2 ^ (8 * l) := by
      rw [hp, Nat.mod_mul_right_div_self]
    rw [h1, h2, ih]

/-- Setting `n + 1` pages from `first`: page `first` alone, then `n` pages from `first + 1`. -/
theorem setPages_cons (μ : Memory) (first n : Nat) (acc : Option Access) :
    μ.setPages first (n + 1) acc = (μ.setPages first 1 acc).setPages (first + 1) n acc := by
  cases acc <;> simp [Memory.setPages, List.range_succ_eq_map, List.foldl_map, Nat.add_assoc,
    Nat.add_comm 1]

/-- Counting over `n + 1` pages from `p`: page `p`, then `n` pages from `p + 1`. -/
theorem countP_range_cons (f : Nat → Bool) (n : Nat) :
    (List.range (n + 1)).countP f = (if f 0 then 1 else 0) + (List.range n).countP (fun k => f (k + 1)) := by
  rw [List.range_succ_eq_map, List.countP_cons, List.countP_map]
  simp only [Function.comp_def, Nat.succ_eq_add_one]
  split <;> omega

/-- `fetch`'s gas table $\mathsf{M}_{Y}$ at the case $\varphi_{10}$ (unknown cases as `none`). -/
theorem cgasY_eq (c : Nat) :
    Constants.CgasY (if c < 16 then some c else none) =
      if c = 0 then (390, 0) else if c = 1 then (103, 0) else if c = 2 then (80, 96)
      else if c = 3 then (85, 96) else if c = 4 then (85, 96) else if c = 5 then (171, 0)
      else if c = 6 then (171, 0) else if c = 7 then (85, 96) else if c = 8 then (84, 0)
      else if c = 9 then (88, 0) else if c = 10 then (111, 0) else if c = 11 then (317, 0)
      else if c = 12 then (250, 0) else if c = 13 then (95, 96) else if c = 14 then (287, 400)
      else if c = 15 then (355, 344) else (80, 0) := by
  rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | c <;>
    simp [Constants.CgasY]

end Spec.Acc
