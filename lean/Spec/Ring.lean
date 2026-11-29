import Spec.Bls12381Codec
import JamCrypto.Ring

/-! # Characterisation of jam-lean's ring root (`JamCrypto.Ring`, `JamCrypto.Fr`)

The refinement proofs of `crates/jam-ring` use jam-lean's ring code only through these lemmas:
loops restated as iterates or folds of named step functions. -/

namespace Spec.Ring

open JamCrypto JamCrypto.Fr

/-- A `for` loop whose body always yields `f s` iterates `f`. -/
theorem forIn_iter {α σ : Type} (l : List α) (f : σ → σ) (init : σ) :
    forIn (m := Id) l init (fun _ s => pure (ForInStep.yield (f s))) = pure (f^[l.length] init) := by
  induction l generalizing init with
  | nil => rfl
  | cons _ l ih => simp only [List.forIn_cons, pure_bind, List.length_cons, Function.iterate_succ_apply]; exact ih _

theorem range_forIn {σ : Type} (n : Nat) (init : σ) (b : Nat → σ → Id (ForInStep σ)) :
    forIn (m := Id) [:n] init b = forIn (m := Id) (List.range' 0 n) init b := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; simp [Std.Legacy.Range.size]

/-! ## $\mathbb{F}_r$ operations -/

theorem fr_add_eq (x y : Nat) (hx : x < R) (hy : y < R) : Fr.add x y = (x + y) % R := by
  show (if x + y ≥ R then x + y - R else x + y) = _
  split
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]

theorem fr_sub_eq (x y : Nat) (hx : x < R) (hy : y < R) : Fr.sub x y = Modular.subMod x y R := by
  rw [Spec.CryptoField.subMod_eq, Nat.mod_eq_of_lt hy]
  unfold Fr.sub
  split
  · rw [show x + R - y = (x - y) + R by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]

theorem fr_neg_eq (x : Nat) (hx : x < R) : Fr.neg x = Modular.subMod 0 x R := by
  rw [Spec.CryptoField.subMod_eq, Nat.mod_eq_of_lt hx]
  unfold Fr.neg
  split
  · rename_i h; simp at h; subst h; simp
  · rename_i h; simp at h; rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem fr_mul_eq (x y : Nat) : Fr.mul x y = x * y % R := rfl
theorem fr_sq_eq (x : Nat) : Fr.sq x = x * x % R := rfl
theorem fr_inv_eq (x : Nat) : Fr.inv x = Field.invMod x R := rfl
theorem fr_pow_eq (a e : Nat) : Fr.pow a e = a ^ e % R := Spec.Bls12381.field_powMod_eq a e R
theorem R_val : R = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001 := rfl

/-! ## `Fr.sqrt?` -/

/-- One step of the search for the order of $t$: square while $t \ne 1$. -/
def ordStep (s : Nat × Nat) : Nat × Nat := if s.2 != 1 then (s.1 + 1, Fr.sq s.2) else (s.1, s.2)

/-- One step of `Fr.sqrt?`'s outer loop on $(x, t, m, c)$. -/
def sqrtStep (s : Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat :=
  if s.2.1 != 1 then
    let i := (ordStep^[s.2.2.1] (0, s.2.1)).1
    if i < s.2.2.1 then
      let b := Fr.sq^[s.2.2.1 - i - 1] s.2.2.2
      (mul s.1 b, mul s.2.1 (Fr.sq b), i, Fr.sq b)
    else (s.1, s.2.1, s.2.2.1, s.2.2.2)
  else (s.1, s.2.1, s.2.2.1, s.2.2.2)

/-- `Fr.sqrt?` as an iterate of `sqrtStep`. -/
theorem sqrt_eq (a : Nat) : Fr.sqrt? a =
    if a % R == 0 then some 0 else
    let w := pow (a % R) ((T - 1) / 2)
    let s := sqrtStep^[S + 1] (mul (a % R) w, mul (mul (a % R) w) w, S, rootOfUnity)
    if Fr.sq s.1 == a % R then some s.1 else none := by
  unfold Fr.sqrt?
  simp only [Id.run]
  split
  · rfl
  · rw [range_forIn]
    have hb : (fun (_ : Nat) (s : Nat × Nat × Nat × Nat) =>
        if (s.2.1 != 1) = true then do
          let s1 ← forIn (m := Id) [:s.2.2.1] (0, s.2.1) fun _ s =>
              if (s.2 != 1) = true then pure (ForInStep.yield (s.1 + 1, Fr.sq s.2))
              else pure (ForInStep.yield (s.1, s.2))
          if s1.1 < s.2.2.1 then do
              let s2 ← forIn (m := Id) [:s.2.2.1 - s1.1 - 1] s.2.2.2 fun _ s => pure (ForInStep.yield (Fr.sq s))
              pure (ForInStep.yield (mul s.1 s2, mul s.2.1 (Fr.sq s2), s1.1, Fr.sq s2))
            else pure (ForInStep.yield (s.1, s.2.1, s.2.2.1, s.2.2.2))
        else pure (ForInStep.yield (s.1, s.2.1, s.2.2.1, s.2.2.2))) =
        fun _ s => pure (ForInStep.yield (sqrtStep s)) := by
      funext _ s
      unfold sqrtStep
      split
      · rw [range_forIn, Spec.CryptoField.forIn_ite_iterate]
        have ho : (fun s : Nat × Nat => if (s.2 != 1) = true then (s.1 + 1, Fr.sq s.2) else (s.1, s.2)) = ordStep := by
          funext s; rfl
        simp only [ho, List.length_range', pure_bind]
        split
        · rw [range_forIn, forIn_iter]; simp only [List.length_range', pure_bind]
        · rfl
      · rfl
    rw [hb, forIn_iter]
    simp only [List.length_range', pure_bind]
    rfl

/-! ## `Fr.batchInv` -/

/-- The first loop of `batchInv`: prefix products of the nonzero entries. -/
def bStep1 (s : Array Nat × Nat) (x : Nat) : Array Nat × Nat :=
  if x != 0 then (s.1.push s.2, mul s.2 x) else (s.1.push s.2, s.2)

/-- The second loop of `batchInv`, from the last entry down. -/
def bStep2 (xs pre : Array Nat) (s : Nat × Array Nat) (k : Nat) : Nat × Array Nat :=
  if xs[xs.size - 1 - k]! != 0 then
    (mul s.1 xs[xs.size - 1 - k]!, s.2.set! (xs.size - 1 - k) (mul s.1 pre[xs.size - 1 - k]!))
  else (s.1, s.2)

theorem batchInv_eq (xs : Array Nat) : Fr.batchInv xs =
    let s1 := xs.toList.foldl bStep1 (#[], 1)
    ((List.range' 0 xs.size).foldl (bStep2 xs s1.1) (Fr.inv s1.2, Array.replicate xs.size 0)).2 := by
  unfold Fr.batchInv
  simp only [Id.run]
  rw [← Array.forIn_toList, Spec.Bls12381.forIn_ite_state, pure_bind, range_forIn, Spec.Bls12381.forIn_ite_state,
    pure_bind]
  have : Array.mkEmpty (α := Nat) xs.size = #[] := rfl
  rw [this]
  rfl

/-! ## The ring curve -/

namespace Curve

open JamCrypto.Ring.Curve

/-- Building `smulW`'s table: append `last + p`. -/
def tblStep (p : Ext) (t : Array Ext) : Array Ext := t.push (addE t.back! p)

/-- One window of `smulW`. -/
def wStep (tbl : Array Ext) (k nd : Nat) (acc : Ext) (i : Nat) : Ext :=
  let acc := dblE (dblE (dblE (dblE acc)))
  if (k >>> (4 * (nd - 1 - i))) % 16 != 0 then addE acc tbl[(k >>> (4 * (nd - 1 - i))) % 16]! else acc

theorem smulW_eq (p : Ext) (k : Nat) : smulW p k =
    (List.range' 0 ((k.log2 + 4) / 4)).foldl (wStep ((tblStep p)^[14] #[Ext.zero, p]) k ((k.log2 + 4) / 4))
      Ext.zero := by
  unfold smulW
  simp only [Id.run]
  rw [range_forIn, forIn_iter, pure_bind, range_forIn, Spec.Bls12381.forIn_ite_state, pure_bind]
  simp only [List.length_range']
  rfl

theorem A_eq : A = R - 5 := rfl
theorem D_eq : D = 45022363124591815672509500913686876175488063829319466900776701791074614335719 := rfl
theorem N_eq : N = 13108968793781547619861935127046491459309155893440570251786403306729687672801 := rfl
theorem zero_eq : Ext.zero = ⟨0, 1, 0, 1⟩ := rfl
theorem toExt_eq (p : Aff) : p.toExt = ⟨p.x, p.y, mul p.x p.y, 1⟩ := rfl
theorem onCurve_eq (p : Aff) : onCurve p =
    (add (mul A (Fr.sq p.x)) (Fr.sq p.y) == add 1 (mul D (mul (Fr.sq p.x) (Fr.sq p.y)))) := rfl
theorem addE_eq (p q : Ext) : addE p q =
    ⟨mul (sub (sub (mul (add p.x p.y) (add q.x q.y)) (mul p.x q.x)) (mul p.y q.y)) (sub (mul p.z q.z) (mul D (mul p.t q.t))),
     mul (add (mul p.z q.z) (mul D (mul p.t q.t))) (sub (mul p.y q.y) (mul A (mul p.x q.x))),
     mul (sub (sub (mul (add p.x p.y) (add q.x q.y)) (mul p.x q.x)) (mul p.y q.y)) (sub (mul p.y q.y) (mul A (mul p.x q.x))),
     mul (sub (mul p.z q.z) (mul D (mul p.t q.t))) (add (mul p.z q.z) (mul D (mul p.t q.t)))⟩ := rfl
theorem dblE_eq (p : Ext) : dblE p =
    ⟨mul (sub (sub (Fr.sq (add p.x p.y)) (Fr.sq p.x)) (Fr.sq p.y))
        (sub (add (mul A (Fr.sq p.x)) (Fr.sq p.y)) (add (Fr.sq p.z) (Fr.sq p.z))),
     mul (add (mul A (Fr.sq p.x)) (Fr.sq p.y)) (sub (mul A (Fr.sq p.x)) (Fr.sq p.y)),
     mul (sub (sub (Fr.sq (add p.x p.y)) (Fr.sq p.x)) (Fr.sq p.y)) (sub (mul A (Fr.sq p.x)) (Fr.sq p.y)),
     mul (sub (add (mul A (Fr.sq p.x)) (Fr.sq p.y)) (add (Fr.sq p.z) (Fr.sq p.z))) (add (mul A (Fr.sq p.x)) (Fr.sq p.y))⟩ := rfl
theorem isZero_eq (p : Ext) : p.isZero = (p.x == 0 && p.y == p.z && p.z != 0) := rfl
theorem toAff_eq (p : Ext) : p.toAff = ⟨mul p.x (Fr.inv p.z), mul p.y (Fr.inv p.z)⟩ := rfl
theorem normalize_eq (ps : Array Ext) : normalize ps =
    (ps.zip (Fr.batchInv (ps.map (·.z)))).map fun (p, zi) => ⟨mul p.x zi, mul p.y zi⟩ := rfl
theorem inSubgroup_eq (p : Aff) : inSubgroup p = (smulW p.toExt N).isZero := rfl

/-- `decodeUnchecked` without `do`. -/
theorem decodeUnchecked_eq (bs : List UInt8) : decodeUnchecked bs =
    if bs.length != 32 then none else
    if Field.ofLE bs % 2 ^ 255 ≥ R then none else
    if sub A (mul D (Fr.sq (Field.ofLE bs % 2 ^ 255))) == 0 then none else
    match Fr.sqrt? (mul (sub 1 (Fr.sq (Field.ofLE bs % 2 ^ 255)))
        (Fr.inv (sub A (mul D (Fr.sq (Field.ofLE bs % 2 ^ 255)))))) with
    | none => none
    | some x => some ⟨if Field.ofLE bs ≥ 2 ^ 255 then (if x ≤ Fr.neg x then Fr.neg x else x)
        else (if x ≤ Fr.neg x then x else Fr.neg x), Field.ofLE bs % 2 ^ 255⟩ := by
  unfold decodeUnchecked
  simp only []
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · cases Fr.sqrt? _ with
        | none => rfl
        | some x =>
          by_cases h1 : Field.ofLE bs ≥ 2 ^ 255 <;> by_cases h2 : x ≤ Fr.neg x <;>
            simp only [Option.bind_eq_bind, Option.bind_some, h1, h2, ↓reduceIte]

theorem decode_eq (bs : List UInt8) : decode bs =
    match decodeUnchecked bs with
    | none => none
    | some p => if onCurve p && inSubgroup p then some p else none := by
  unfold decode; cases decodeUnchecked bs <;> rfl

theorem blindingBase081_eq : blindingBase081 =
    ⟨23335687741101763108036518445642207119627658113885888016488710494487028845889,
     5552214580375038693022409684979828600325210968745774080859660443337357929963⟩ := rfl
theorem padding081_eq : padding081 =
    ⟨26913883415342152801331916189968962157924271221160514298872262294143390094043,
     30874728313203001508631936119690348239461579770372782660098261717479009115354⟩ := rfl
theorem accumulatorBase081_eq : accumulatorBase081 =
    ⟨14056632001415368875257708737821299882600475929746323097150942355715730684350,
     10322661992765989500407719465917595459409463902187386706652408883505670839210⟩ := rfl

end Curve

theorem ofLE_eq (bs : List UInt8) : Field.ofLE bs = Field.ofBE bs.reverse := rfl
theorem T_eq : T = (R - 1) / 2 ^ 32 := rfl
theorem S_eq : S = 32 := rfl
theorem generator_eq : generator = 7 := rfl
theorem rootOfUnity_eq : rootOfUnity = pow 7 T := rfl

/-! ## Ring sizes, bit reversal, blinding multiples -/

theorem nextPow2_eq (m : Nat) : JamCrypto.Ring.nextPow2 m =
    (fun p => if p < m then 2 * p else p)^[m.log2 + 2] 1 := by
  unfold JamCrypto.Ring.nextPow2
  simp only [Id.run]
  rw [range_forIn]
  have := Spec.CryptoField.forIn_ite_iterate (List.range' 0 (m.log2 + 2)) (fun p => decide (p < m)) (fun p => 2 * p)
    (fun p => p) 1
  simp only [decide_eq_true_eq] at this
  rw [this, pure_bind, List.length_range']
  rfl

theorem bitrev_eq (bits i : Nat) : JamCrypto.Ring.bitrev bits i =
    ((fun s : Nat × Nat => (2 * s.1 + s.2 % 2, s.2 / 2))^[bits] (0, i)).1 := by
  unfold JamCrypto.Ring.bitrev
  simp only [Id.run]
  rw [range_forIn, forIn_iter, pure_bind, List.length_range']
  rfl

/-! ## The NTT -/

/-- The bit-reversal permutation step at `i`. -/
def permStep (bits : Nat) (v : Array Nat) (i : Nat) : Array Nat :=
  if i < JamCrypto.Ring.bitrev bits i then v.swapIfInBounds i (JamCrypto.Ring.bitrev bits i) else v

/-- The twiddles $w_l^k$, $k < l/2$, of a stage of length `len`, $w_l = w^{n/l}$. -/
def twiddles (w n len : Nat) : Array Nat :=
  ((fun s : Array Nat × Nat => (s.1.push s.2, mul s.2 (pow w (n / len))))^[len / 2] (#[], 1)).1

/-- One butterfly: block `s`, position `k`. -/
def bfly (tw : Array Nat) (len s : Nat) (v : Array Nat) (k : Nat) : Array Nat :=
  (v.set! (s * len + k) (add v[s * len + k]! (mul v[s * len + k + len / 2]! tw[k]!))).set!
    (s * len + k + len / 2) (sub v[s * len + k]! (mul v[s * len + k + len / 2]! tw[k]!))

/-- The butterflies of block `s`. -/
def block (tw : Array Nat) (len : Nat) (v : Array Nat) (s : Nat) : Array Nat :=
  (List.range' 0 (len / 2)).foldl (bfly tw len s) v

/-- One stage on (vector, length). -/
def stage (w n : Nat) (st : Array Nat × Nat) : Array Nat × Nat :=
  ((List.range' 0 (n / st.2)).foldl (block (twiddles w n st.2) st.2) st.1, 2 * st.2)

theorem ntt_eq (a : Array Nat) (w : Nat) : JamCrypto.Ring.ntt a w =
    ((stage w a.size)^[a.size.log2]
      ((List.range' 0 a.size).foldl (permStep a.size.log2) a, 2)).1 := by
  unfold JamCrypto.Ring.ntt
  simp only [Id.run]
  rw [range_forIn, Spec.Bls12381.forIn_ite_prop, pure_bind, range_forIn]
  have hb : (fun (_ : Nat) (st : Array Nat × Nat) => (do
      let tw ← forIn (m := Id) [:st.2 / 2] (Array.mkEmpty (st.2 / 2), 1) fun _ s =>
          pure (ForInStep.yield (s.1.push s.2, mul s.2 (pow w (a.size / st.2))))
      let v ← forIn (m := Id) [:a.size / st.2] st.1 fun s v => do
          let v' ← forIn (m := Id) [:st.2 / 2] v fun k v3 =>
              pure (ForInStep.yield
                ((v3.set! (s * st.2 + k) (add v3[s * st.2 + k]! (mul v3[s * st.2 + k + st.2 / 2]! tw.1[k]!))).set!
                  (s * st.2 + k + st.2 / 2) (sub v3[s * st.2 + k]! (mul v3[s * st.2 + k + st.2 / 2]! tw.1[k]!))))
          pure (ForInStep.yield v')
      pure (ForInStep.yield (v, 2 * st.2)) : Id (ForInStep (Array Nat × Nat)))) =
      fun _ st => pure (ForInStep.yield (stage w a.size st)) := by
    funext _ st
    simp only [range_forIn, forIn_iter, Spec.Bls12381.forIn_yield_foldl, pure_bind, List.length_range']
    rfl
  rw [hb, forIn_iter, pure_bind, List.length_range']
  rfl

/-! ## `Srs.parse`

jam-lean's `u64LE` is private, so `parseAlt` restates `Srs.parse` verbatim with `u64At` (the same
code) in its place; `parse_alt` checks they are the same function (definitionally). -/

def u64At (bs : ByteArray) (off : Nat) : Nat := Id.run do
  let mut v := 0
  for i in [0:8] do
    v := v + (bs.get! (off + i)).toNat * 256 ^ i
  return v

def parseAlt (bs : ByteArray) (maxG1 : Nat := 6145) : Except String JamCrypto.Ring.Srs := do
  if bs.size < 8 then throw "SRS: truncated"
  let n1 := u64At bs 0
  let off2 := 8 + 96 * n1
  if bs.size < off2 + 8 then throw "SRS: truncated G1"
  let mut g1 : Array G1.Aff := Array.mkEmpty (min n1 maxG1)
  for i in [0:min n1 maxG1] do
    match G1.decodeUncompressed bs (8 + 96 * i) with
    | some p => g1 := g1.push p
    | none => throw s!"SRS: bad G1 point {i}"
  let n2 := u64At bs off2
  if bs.size < off2 + 8 + 192 * n2 then throw "SRS: truncated G2"
  let mut g2 : Array ByteArray := #[]
  for i in [0:n2] do
    let o := off2 + 8 + 192 * i
    g2 := g2.push (bs.extract o (o + 192))
  return ⟨g1, g2, []⟩

theorem parse_alt (bs : ByteArray) (maxG1 : Nat) : JamCrypto.Ring.Srs.parse bs maxG1 = parseAlt bs maxG1 := rfl

/-- The G1 points at offsets `8 + 96 i`, `i < cnt`, if all decode. -/
def decodeAll (bs : ByteArray) (cnt : Nat) : Option (Array G1.Aff) :=
  (List.range' 0 cnt).foldlM (fun g i => (G1.decodeUncompressed bs (8 + 96 * i)).map g.push) #[]

/-- The G2 encodings: `n2` blocks of 192 octets from `off`. -/
def g2Blocks (bs : ByteArray) (off n2 : Nat) : Array ByteArray :=
  (List.range' 0 n2).foldl (fun g i => g.push (bs.extract (off + 192 * i) (off + 192 * i + 192))) #[]

/-- The tail of `Srs.parse` after the G1 points: the G2 count and encodings. -/
def parseG2 (bs : ByteArray) (n1 : Nat) (g1 : Array G1.Aff) : Option JamCrypto.Ring.Srs :=
  if bs.size < 8 + 96 * n1 + 8 + 192 * u64At bs (8 + 96 * n1) then none else
  some ⟨g1, g2Blocks bs (8 + 96 * n1 + 8) (u64At bs (8 + 96 * n1)), []⟩

/-- `Srs.parse` after the G1 count `n1`. -/
def parseTail (bs : ByteArray) (n1 maxG1 : Nat) : Option JamCrypto.Ring.Srs :=
  if bs.size < 8 + 96 * n1 + 8 then none else
  (decodeAll bs (min n1 maxG1)).bind (parseG2 bs n1)

/-- `Srs.parse` as an `Option` (which error it throws is not characterised). -/
def parseOpt (bs : ByteArray) (maxG1 : Nat) : Option JamCrypto.Ring.Srs :=
  if bs.size < 8 then none else parseTail bs (u64At bs 0) maxG1

theorem decode_loop (bs : ByteArray) (l : List Nat) (init : Array G1.Aff) :
    (forIn (m := Except String) l init (fun i s =>
      match G1.decodeUncompressed bs (8 + 96 * i) with
      | some p => pure (ForInStep.yield (s.push p))
      | none => do
        throw (toString "SRS: bad G1 point " ++ toString i)
        pure (ForInStep.yield s))).toOption =
      l.foldlM (fun g i => (G1.decodeUncompressed bs (8 + 96 * i)).map g.push) init := by
  induction l generalizing init with
  | nil => rfl
  | cons i l ih =>
    rw [List.forIn_cons, List.foldlM_cons]
    cases h : G1.decodeUncompressed bs (8 + 96 * i) with
    | none => rfl
    | some p => exact ih _

theorem except_bind_toOption {ε α β : Type} (X : Except ε α) (f : α → Except ε β) :
    (X >>= f).toOption = match X.toOption with | none => none | some a => (f a).toOption := by
  cases X <;> rfl

theorem except_throw_bind {ε α β : Type} (e : ε) (f : α → Except ε β) :
    ((throw e : Except ε α) >>= f).toOption = none := rfl

theorem forIn_yield_foldl_m {m : Type → Type} [Monad m] [LawfulMonad m] {σ : Type} (l : List Nat)
    (f : Nat → σ → σ) (init : σ) :
    forIn (m := m) l init (fun j s => pure (ForInStep.yield (f j s))) = pure (l.foldl (fun s j => f j s) init) := by
  induction l generalizing init with
  | nil => rfl
  | cons _ l ih => simp only [List.forIn_cons, pure_bind, List.foldl_cons]; exact ih _

theorem range_forIn_m {m : Type → Type} [Monad m] {σ : Type} (n : Nat) (init : σ) (b : Nat → σ → m (ForInStep σ)) :
    forIn (m := m) [:n] init b = forIn (m := m) (List.range' 0 n) init b := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; simp [Std.Legacy.Range.size]

theorem bind_toOption_eq {ε α β : Type} (L : Except ε α) (K : α → Except ε β) (d : Option α)
    (G : α → Option β) (hL : L.toOption = d) (hK : ∀ a, (K a).toOption = G a) :
    (L >>= K).toOption = d.bind G := by
  cases L with
  | error e => subst hL; rfl
  | ok a => subst hL; exact hK a

theorem parse_toOption (bs : ByteArray) (maxG1 : Nat) :
    (JamCrypto.Ring.Srs.parse bs maxG1).toOption = parseOpt bs maxG1 := by
  rw [parse_alt]
  unfold parseAlt parseOpt parseTail
  simp only []
  by_cases h1 : bs.size < 8
  · simp only [h1, ↓reduceIte]; exact except_throw_bind _ _
  · by_cases h2 : bs.size < 8 + 96 * u64At bs 0 + 8
    · simp only [h1, h2, ↓reduceIte]; exact except_throw_bind _ _
    · simp only [h1, h2, ↓reduceIte]
      have hm : Array.mkEmpty (α := G1.Aff) (min (u64At bs 0) maxG1) = #[] := rfl
      simp only [range_forIn_m, hm]
      refine bind_toOption_eq _ _ _ _ (decode_loop bs _ _) ?_
      intro g1
      unfold parseG2
      split
      · exact except_throw_bind _ _
      · rw [forIn_yield_foldl_m]
        simp only [g2Blocks, Nat.add_assoc]
        rfl

theorem u64At_eq (bs : ByteArray) (off : Nat) :
    u64At bs off = (List.range' 0 8).foldl (fun v i => v + (bs.get! (off + i)).toNat * 256 ^ i) 0 := by
  unfold u64At
  simp only [Id.run]
  rw [range_forIn, Spec.Bls12381.forIn_yield_foldl, pure_bind]
  rfl

/-! ## Blinding multiples, columns, root -/

open JamCrypto.Ring in
theorem blindingMultiples_eq (k : Consts) : blindingMultiples k =
    Curve.normalize ((fun s : Array Curve.Ext × Curve.Ext => (s.1.push s.2, Curve.dblE s.2))^[scalarBits]
      (#[], k.blinding.toExt)).1 := by
  unfold blindingMultiples
  simp only [Id.run]
  rw [range_forIn, forIn_iter, pure_bind, List.length_range']
  rfl

open JamCrypto.Ring in
/-- With no selector cache, `commitPoints` commits all three columns. -/
theorem commitPoints_nil (srs : Srs) (h : srs.selectors = []) (dom : Nat) (keys : List Curve.Aff) (k : Consts) :
    commitPoints srs dom keys k =
      commitColumn srs ((pointsColumn dom keys k).map (·.x) ++ Array.replicate (dom - (pointsColumn dom keys k).size) 0) ++
      commitColumn srs ((pointsColumn dom keys k).map (·.y) ++ Array.replicate (dom - (pointsColumn dom keys k).size) 0) ++
      commitColumn srs (selectorColumn dom) := by
  unfold commitPoints
  rw [h]
  rfl

open JamCrypto.Ring in
theorem commitColumn_g1 (s t : Srs) (h : s.g1 = t.g1) (evals : Array Nat) :
    commitColumn s evals = commitColumn t evals := by
  unfold commitColumn; rw [h]

theorem lookup_map (doms : List Nat) (f : Nat → List UInt8) (d : Nat) :
    (doms.map fun e => (e, f e)).lookup d = if d ∈ doms then some (f d) else none := by
  induction doms with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.lookup_cons, List.mem_cons]
    by_cases hd : d = e
    · subst hd; simp
    · have : (d == e) = false := by simp [hd]
      simp [this, ih, hd]

open JamCrypto.Ring in
/-- The selector cache is only a cache: `Ring.root` of an SRS with selectors precomputed by
    `withSelectors` equals `Ring.root` of the SRS without them. -/
theorem root_withSelectors (srs : Srs) (h : srs.selectors = []) (sizes : List Nat) (ringSize : Nat)
    (keys : List (List UInt8)) (k : Consts) :
    root (withSelectors srs sizes) ringSize keys k = root srs ringSize keys k := by
  unfold root
  simp only [withSelectors]
  by_cases hs : srs.g1.size < domainSize ringSize
  · simp only [hs, ↓reduceIte]
  · simp only [hs, ↓reduceIte]
    unfold commitPoints
    rw [h]
    simp only [lookup_map, List.lookup]
    have hg : ∀ ev, commitColumn { srs with selectors :=
        ((sizes.map domainSize).eraseDups.filter (· ≤ srs.g1.size)).map fun d => (d, commitColumn srs (selectorColumn d)) } ev =
        commitColumn srs ev := fun ev => commitColumn_g1 _ _ rfl ev
    simp only [hg]
    by_cases hm : domainSize ringSize ∈ (sizes.map domainSize).eraseDups.filter (· ≤ srs.g1.size)
    · simp only [hm, ↓reduceIte]
    · simp only [hm, ↓reduceIte]

section
open JamCrypto.Ring
theorem v081Vectors_eq : Consts.v081 .vectors =
    { blinding := Curve.blindingBase081, padding := Curve.padding081, seed := Curve.accumulatorBase081
      label := "Bandersnatch-SHA512-ELL2-v1".toUTF8.toList } := rfl
theorem scalarBits_eq : scalarBits = 253 := rfl
theorem domainSize_eq (n : Nat) : domainSize n = nextPow2 (n + 4 + 253) := rfl
theorem keysetSize_eq (dom : Nat) : keysetSize dom = dom - 3 - 253 - 1 := rfl
theorem domain081_eq : domain081 = 2048 := rfl
theorem omega_eq (dom : Nat) : omega dom = pow 7 ((R - 1) / dom) := rfl
theorem interpolate_eq (evals : Array Nat) : interpolate evals =
    (ntt evals (inv (omega evals.size))).map (mul · (inv evals.size)) := rfl
theorem commitColumn_eq (srs : Srs) (evals : Array Nat) :
    commitColumn srs evals = G1.compress (G1.msm srs.g1 (interpolate evals)).toAff := rfl
theorem pointsColumn_eq (dom : Nat) (keys : List Curve.Aff) (k : Consts) : pointsColumn dom keys k =
    (keys.take (keysetSize dom)).toArray ++
      Array.replicate (keysetSize dom - (keys.take (keysetSize dom)).length) k.padding ++ blindingMultiples k := rfl
theorem selectorColumn_eq (dom : Nat) :
    selectorColumn dom = Array.replicate (keysetSize dom) 1 ++ Array.replicate (dom - keysetSize dom) 0 := rfl
theorem root_eq (srs : Srs) (ringSize : Nat) (keys : List (List UInt8)) (k : Consts) : root srs ringSize keys k =
    if srs.g1.size < domainSize ringSize then [] else
    commitPoints srs (domainSize ringSize) (keys.map fun key => (Curve.decode key).getD k.padding) k := rfl
end

end Spec.Ring
