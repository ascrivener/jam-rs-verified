import Generated.JamShuffle.Funs
import Spec.JamShuffle
import Bridge.JamShuffle
import Refines.JamHash.Blake2b

/-! # The Rust shuffle refines jam-lean's (GP v0.8.1 Appendix F)

The proofs use jam-lean only through the characterisation lemmas of `Spec/JamShuffle.lean`.

`shuffle_spec` states that `crates/jam-shuffle`'s `shuffle`, as translated by Aeneas, returns
without panicking and equals jam-lean's $\mathcal{F}$, with no hypotheses. The Rust entropy is a
`u32` slice (what $\mathcal{Q}_l$ produces, GP eq. F.3), so the theorem covers jam-lean's
$\mathcal{F}(\mathbf{s}, \mathbf{r})$ for every $\mathbf{r}$ with entries below $2^{32}$.

`seq_from_hash_spec` and `shuffle_hash_spec` (GP eq. F.3) take the hash as a parameter: they hold for
every `jam_hash::Blake2b256` instance whose `hash256` satisfies `Bridge.HashRefines`
(`Bridge/Hash.lean`: it returns `JAM.Blake2b.hash256` of its input, without panicking), given
`|h| + 4 ≤ usize::MAX`. The hypothesis is satisfiable, and discharged for the proved Rust Blake2b:
`seq_from_hash_blake2b` and `shuffle_hash_blake2b` apply the theorems to `jam_hash::Blake2b`
(`Refines.JamHash.Blake2b.blake2b_hashRefines`), with no hash hypothesis left. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamShuffle

open jam_shuffle Bridge


/-- Reading $r_k$, with a missing value read as 0 (as jam-lean's `headD 0`). -/
theorem entropy_read_spec (r : Slice U32) (k : Usize) :
    (if k < r.len then r.index_usize k else ok 0#u32) ⦃ rk =>
      rk.val = ((nats r).drop k.val).headD 0 ⦄ := by
  split
  · step
    have hk : k.val < r.length := by scalar_tac
    simp [List.headD_eq_head?_getD, rk_post, List.getElem?_eq_getElem hk]
  · simp_all [List.headD_eq_head?_getD]

set_option maxHeartbeats 1000000 in
/-- Loop of `shuffle`: the first `m` places of `s` hold the elements not yet taken, and `k`
    entropy values have been used; the loop appends $\mathcal{F}$ of the former against the rest. -/
theorem shuffle_loop_spec {T : Type} (s : alloc.vec.Vec T) (r : Slice U32)
    (out : alloc.vec.Vec T) (m k : Usize)
    (hm : m.val ≤ s.length) (hk : k.val + m.val ≤ Usize.max)
    (hout : out.length + m.val ≤ Usize.max) :
    shuffle_loop s r out m k ⦃ out' =>
      out'.val = out.val ++ JAM.Shuffle.shuffle (s.val.take m.val) ((nats r).drop k.val) ⦄ := by
  unfold shuffle_loop
  split
  · step with entropy_read_spec r k as ⟨rk, hrk⟩
    step*
    case hm => simp [index_mut_back_post]; scalar_tac
    case hout => simp [out1_post]; scalar_tac
    have hlen : (s.val.take m.val).length = m.val := by simp; scalar_tac
    have hne : s.val.take m.val ≠ [] := by
      intro h; have := congrArg List.length h; rw [hlen] at this; simp at this; scalar_tac
    have hi1 : i1.val = rk.val := by
      rw [i1_post]; simp only [UScalar.cast_val_eq]
      apply Nat.mod_eq_of_lt
      rcases System.Platform.numBits_eq with h | h <;> rw [UScalarTy.Usize_numBits_eq, h] <;> scalar_tac
    have hi : ((nats r).drop k.val).headD 0 % (s.val.take m.val).length = i2.val := by
      rw [hlen, ← hrk, ← hi1, i2_post]
    rw [out'_post, out1_post, Spec.Shuffle.shuffle_of_ne_nil _ _ hne, List.append_assoc,
      List.singleton_append]
    congr 2
    · simp only [hi, t_post, List.getElem_take]
    · rw [hi]
      congr 1
      · rw [index_mut_back_post, List.getLast_eq_getElem]
        simp only [alloc.vec.Vec.set_val_eq, List.take_set, List.take_take, hlen, i3_post, t1_post,
          List.getElem_take]
        congr 2
        omega
      · rw [k1_post, List.tail_drop]
  · have : m.val = 0 := by scalar_tac
    simp [this, Spec.Shuffle.shuffle_nil]
termination_by m.val
decreasing_by scalar_decr_tac

/-- $\mathcal{F}$ (GP eq. F.1): the Rust `shuffle s r` returns exactly
    `JAM.Shuffle.shuffle s r`, for every `Copy` type of elements and every entropy sequence `r`
    (jam-lean reads a missing $r_k$ as 0, and so does the Rust). -/
theorem shuffle_spec {T : Type} (inst : core.marker.Copy T) (s : alloc.vec.Vec T)
    (r : Slice U32) :
    shuffle inst s r ⦃ out => out.val = JAM.Shuffle.shuffle s.val (nats r) ⦄ := by
  unfold shuffle
  have := shuffle_loop_spec s r (alloc.vec.Vec.new T) s.len 0#usize (by simp) (by scalar_tac)
    (by simp)
  simpa using this

/-! ## $\mathcal{Q}_l$ and $\mathcal{F}(\mathbf{s}, h)$ (GP eq. F.3) -/


theorem hash256_spec {H : Type} {inst : jam_hash.Blake2b256 H} (hH : HashRefines inst.hash256) (m : Slice U8) :
    inst.hash256 m ⦃ b => byteArr b.val = JAM.Blake2b.hash256 (byteArr m.val) ⦄ := by
  obtain ⟨b, hb, hbv⟩ := hH m
  simp [hb, hbv]

/-- Element $i$ of $\mathcal{Q}_l(h)$, as in `Spec.Shuffle.seqFromHash_eq`. -/
abbrev qElem (h : ByteArray) (i : Nat) : Nat :=
  PVM.Num.decodeLE
    ((JAM.Blake2b.hash256 (h ++ ⟨(PVM.Num.encodeLE 4 (i / 8)).toArray⟩)).extract
      (4 * i % 32) (4 * i % 32 + 4)).toList

/-- Inner loop of `seq_from_hash`: copies `h` from index `j` onto `msg`. -/
theorem seq_from_hash_copy_spec (h : Slice U8) (msg : alloc.vec.Vec U8) (j : Usize)
    (hlen : msg.length + (h.length - j.val) ≤ Usize.max) :
    seq_from_hash_loop0_loop0 h msg j ⦃ msg' => msg'.val = msg.val ++ h.val.drop j.val ⦄ := by
  unfold seq_from_hash_loop0_loop0
  simp only
  split
  · step*
    case hlen => simp [msg1_post]; scalar_tac
    rw [msg'_post, msg1_post, i1_post, List.append_assoc, j1_post]
    rw [List.drop_eq_getElem_cons (show j.val < h.val.length by scalar_tac)]
    rfl
  · simp [List.drop_eq_nil_of_le (show h.val.length ≤ j.val by scalar_tac)]
termination_by h.length - j.val
decreasing_by scalar_decr_tac

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Loop of `seq_from_hash`: from index `i`, the loop appends elements $i, \ldots, l-1$ of
    $\mathcal{Q}_l(h)$. The hypothesis on `h`'s length rules out the message `h ⌢ ℰ₄(…)` outgrowing
    `usize::MAX`. -/
theorem seq_from_hash_loop_spec {H : Type} (inst : jam_hash.Blake2b256 H) (hH : HashRefines inst.hash256)
    (l : Usize) (h : Slice U8) (out : alloc.vec.Vec U32) (i : Usize)
    (hh : h.length + 4 ≤ Usize.max) (hout : out.length + (l.val - i.val) ≤ Usize.max) :
    seq_from_hash_loop0 inst l h out i ⦃ out' =>
      out'.val.map (·.val) = out.val.map (·.val) ++
        (List.range' i.val (l.val - i.val)).map (qElem (byteArr h.val)) ⦄ := by
  unfold seq_from_hash_loop0
  split
  · step with seq_from_hash_copy_spec h (alloc.vec.Vec.new U8) 0#usize (by simp)
      as ⟨msg, hmsg⟩
    step*
    case h => simp [msg2_post, msg1_post, hmsg]; scalar_tac
    case h => simp [msg3_post, msg2_post, msg1_post, hmsg]; scalar_tac
    step with hash256_spec hH _ as ⟨block, hblock⟩
    step*
    all_goals try scalar_tac
    -- the message is h ⌢ ℰ₄(⌊i/8⌋)
    have hmsg4 : byteArr msg4.val =
        byteArr h.val ++ ⟨(PVM.Num.encodeLE 4 (i.val / 8)).toArray⟩ := by
      have : msg4.val = h.val ++ [i2, i5, i8, i11] := by
        simp [msg4_post, msg3_post, msg2_post, msg1_post, hmsg]
      rw [this, byteArr_append]
      congr 1
      apply ByteArray.ext
      simp only [byteArr, Spec.Shuffle.encodeLE_four, List.map_cons, List.map_nil,
        i11_post, i10_post, i9_post, i8_post, i7_post, i6_post, i5_post, i4_post, i3_post,
        i2_post, i1_post, q_post, UScalar.cast_val_eq, UScalarTy.U8_numBits_eq,
        show (2 : Nat) ^ 8 = 256 from rfl, Nat.mod_mod]
    have hx : x.val = qElem (byteArr h.val) i.val := by
      have ho : 4 * i.val % 32 = o.val := by rw [o_post, i12_post]; omega
      have hb : o.val + 4 ≤ block.val.length := by simp; scalar_tac
      have hderef : (msg4.deref).val = msg4.val := by simp [alloc.vec.Vec.deref]
      unfold qElem
      rw [← hmsg4, ← hderef, ← hblock, ho, byteArr_extract_four _ _ hb,
        Spec.Shuffle.decodeLE_four]
      simp only [x_post, i28_post, i27_post, i26_post, i25_post, i24_post, i23_post, i20_post,
        i17_post, i14_post, i22_post, i19_post, i16_post, i13_post, i21_post, i18_post, i15_post,
        UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
      have h32 : ∀ b : U8, b.val % 2 ^ 32 = b.val := fun b => Nat.mod_eq_of_lt (by scalar_tac)
      have h8 : ∀ b : U8, (UInt8.ofNat b.val).toNat = b.val := fun b => by
        exact UInt8.toNat_ofNat_of_lt' (show b.val < 256 by scalar_tac)
      simp only [h32, h8]
    rw [out'_post, out1_post, show l.val - i.val = (l.val - i29.val) + 1 by scalar_tac,
      List.range'_succ, i29_post]
    simp [hx]
  · have : l.val - i.val = 0 := by scalar_tac
    simp [this]
termination_by l.val - i.val
decreasing_by scalar_decr_tac

/-- $\mathcal{Q}_l$ (GP eq. F.3): for any hash parameter equal to jam-lean's $\mathcal{H}$, the Rust
    `seq_from_hash l h` returns exactly `JAM.Shuffle.seqFromHash l h`. The only hypothesis besides
    the hash's is that `h ⌢ ℰ₄(…)` fits in a `Vec` (`|h| + 4 ≤ usize::MAX`). -/
theorem seq_from_hash_spec {H : Type} (inst : jam_hash.Blake2b256 H) (hH : HashRefines inst.hash256)
    (l : Usize) (h : Slice U8) (hh : h.length + 4 ≤ Usize.max) :
    seq_from_hash inst l h ⦃ r =>
      r.val.map (·.val) = JAM.Shuffle.seqFromHash l.val (byteArr h.val) ⦄ := by
  unfold seq_from_hash
  have := seq_from_hash_loop_spec inst hH l h (alloc.vec.Vec.new U32) 0#usize hh (by simp; scalar_tac)
  rw [Spec.Shuffle.seqFromHash_eq, List.range_eq_range']
  simpa using this

/-- $\mathcal{F}(\mathbf{s}, h)$ (GP eq. F.3): for any hash parameter equal to jam-lean's
    $\mathcal{H}$, the Rust `shuffle_hash s h` returns exactly `JAM.Shuffle.shuffleHash s h`, for
    every `Copy` element type. The only hypothesis besides the hash's is `|h| + 4 ≤ usize::MAX`. -/
theorem shuffle_hash_spec {T H : Type} (cinst : core.marker.Copy T) (inst : jam_hash.Blake2b256 H)
    (hH : HashRefines inst.hash256) (s : alloc.vec.Vec T) (h : Slice U8)
    (hh : h.length + 4 ≤ Usize.max) :
    shuffle_hash cinst inst s h ⦃ out =>
      out.val = JAM.Shuffle.shuffleHash s.val (byteArr h.val) ⦄ := by
  unfold shuffle_hash
  step with seq_from_hash_spec inst hH s.len h hh as ⟨r, hr⟩
  step with shuffle_spec cinst s r.deref as ⟨out, hout⟩
  rw [hout, Spec.Shuffle.shuffleHash_eq]
  have hderef : (r.deref).val = r.val := by simp [alloc.vec.Vec.deref]
  simp only [nats, hderef, hr, alloc.vec.Vec.len_val]

/-- The hash hypothesis of `shuffle_hash_spec` is satisfiable: with `Bridge.model` (jam-lean's own
    $\mathcal{H}$) as the `Blake2b256` instance, the theorem applies. -/
theorem shuffle_hash_model {T : Type} (cinst : core.marker.Copy T) (s : alloc.vec.Vec T)
    (h : Slice U8) (hh : h.length + 4 ≤ Usize.max) :
    shuffle_hash cinst (⟨Bridge.model⟩ : jam_hash.Blake2b256 Unit) s h ⦃ out =>
      out.val = JAM.Shuffle.shuffleHash s.val (byteArr h.val) ⦄ :=
  shuffle_hash_spec cinst ⟨Bridge.model⟩ Bridge.hashRefines_model s h hh

/-- $\mathcal{Q}_l$ with the proved Rust Blake2b-256 (`jam_hash::Blake2b`): `seq_from_hash` returns
    exactly `JAM.Shuffle.seqFromHash l h`, with no hash hypothesis. -/
theorem seq_from_hash_blake2b (l : Usize) (h : Slice U8) (hh : h.length + 4 ≤ Usize.max) :
    seq_from_hash jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256 l h ⦃ r =>
      r.val.map (·.val) = JAM.Shuffle.seqFromHash l.val (byteArr h.val) ⦄ :=
  seq_from_hash_spec _ Refines.JamHash.Blake2b.blake2b_hashRefines l h hh

/-- $\mathcal{F}(\mathbf{s}, h)$ with the proved Rust Blake2b-256 (`jam_hash::Blake2b`):
    `shuffle_hash s h` returns exactly `JAM.Shuffle.shuffleHash s h`, with no hash hypothesis. -/
theorem shuffle_hash_blake2b {T : Type} (cinst : core.marker.Copy T) (s : alloc.vec.Vec T)
    (h : Slice U8) (hh : h.length + 4 ≤ Usize.max) :
    shuffle_hash cinst jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256 s h ⦃ out =>
      out.val = JAM.Shuffle.shuffleHash s.val (byteArr h.val) ⦄ :=
  shuffle_hash_spec cinst _ Refines.JamHash.Blake2b.blake2b_hashRefines s h hh

end Refines.JamShuffle
