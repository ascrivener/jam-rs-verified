import Bridge.JamPvm.Memory
import Spec.JamPvm.Memory

/-! # The Rust PVM memory refines jam-lean's (GP v0.8.1 §4.7, §A.4, §A.5)

Each theorem states that a function of `crates/jam-pvm/src/memory.rs` (the page-based memory), as
translated by Aeneas, returns without panicking and computes jam-lean's value, with the Rust memory
read as jam-lean's through `Bridge.Pvm.memoryOf`, under the invariant `MemInv`, which `empty_spec`
establishes and every mutator keeps. The proofs use jam-lean only through `Spec/JamPvm/Memory.lean`. -/

open Aeneas Aeneas.Std Result
namespace Refines.JamPvm
open jam_pvm Bridge.Pvm

theorem page_size_val : memory.PAGE_SIZE.val = 4096 := by simp [memory.PAGE_SIZE]
theorem dir_pages_val : memory.DIR_PAGES.val = 1024 := by simp [memory.DIR_PAGES]

theorem dir_of_spec (a : U32) : memory.dir_of a ⦃ d => d.val = a.val / 4096 / 1024 ⦄ := by
  unfold memory.dir_of
  step*
  all_goals (simp only [page_size_val, dir_pages_val] at *; try scalar_tac)
  all_goals (simp only [UScalar.cast_val_eq, UScalarTy.numBits]; rw [Nat.mod_eq_of_lt (by scalar_tac)]; simp_all; omega)

theorem page_in_dir_spec (a : U32) : memory.page_in_dir a ⦃ j => j.val = a.val / 4096 % 1024 ⦄ := by
  unfold memory.page_in_dir
  step*
  all_goals simp_all [page_size_val, dir_pages_val]

theorem u32_div_lt (a : U32) : a.val / 4096 / 1024 < 1024 := by
  have : a.val < 2 ^ 32 := by scalar_tac
  omega

theorem page_spec (m : memory.Memory) (a : U32) (hinv : MemInv m) :
    memory.Memory.page m a ⦃ r => r = pageAt m (a.val / 4096) ⦄ := by
  unfold memory.Memory.page
  have hd := u32_div_lt a
  step with dir_of_spec a as ⟨d, hd⟩
  step with alloc.vec.Vec.index_usize_spec as ⟨o, ho⟩
  have e : m.dirs.val[a.val / 4096 / 1024]? = some o := by
    rw [ho, ← hd]; exact List.getElem?_eq_getElem _
  unfold pageAt
  rw [e]
  rcases o with _ | dir
  · simp
  · have hdi := hinv.2.2 _ dir e
    simp only
    step with page_in_dir_spec a as ⟨j, hj⟩
    step with alloc.vec.Vec.index_usize_spec as ⟨o1, ho1⟩
    have e1 : dir.pages.val[a.val / 4096 % 1024]? = some o1 := by
      rw [ho1, ← hj]; exact List.getElem?_eq_getElem _
    rw [e1]
    rcases o1 with _ | pg <;> simp

theorem pageAt_inv {m : memory.Memory} (hinv : MemInv m) {p : Nat} {pg : memory.Page}
    (h : pageAt m p = some pg) : PageInv pg := by
  unfold pageAt at h
  rcases hd : m.dirs.val[p / 1024]? with _ | _ | dir <;> simp only [hd] at h <;> try cases h
  rcases hj : dir.pages.val[p % 1024]? with _ | _ | pg' <;> simp only [hj] at h <;> try cases h
  all_goals exact (hinv.2.2 _ dir hd).2.1 _ _ hj

theorem cast_usize (x : U32) : (UScalar.cast .Usize x).val = x.val := U32.cast_Usize_val_eq x

theorem u32_mod (a : U32) : a.val % 2 ^ 32 = a.val := Nat.mod_eq_of_lt (by scalar_tac)

theorem u32_lt (a : U32) : a.val < 2 ^ 32 := by scalar_tac

/-- jam-lean's octet at `a`, through the bridge. -/
theorem read_bridge (m : memory.Memory) (a : U32) :
    (memoryOf m).read a.val = ((pageAt m (a.val / 4096)).bind fun pg => cellOf pg (a.val % 4096)).getD 0 := by
  rw [Spec.Pvm.read_eq, u32_mod, Std.ExtTreeMap.getD_eq_getD_getElem?, bytes_getElem?,
    if_pos (u32_lt a)]
  rfl

/-- $\mu^\circlearrowleft_a$. -/
theorem read_spec (m : memory.Memory) (a : U32) (hinv : MemInv m) :
    memory.Memory.read m a ⦃ v => byte v = (memoryOf m).read a.val ⦄ := by
  unfold memory.Memory.read
  step with page_spec m a hinv as ⟨o, ho⟩
  rw [read_bridge, ← ho]
  rcases o with _ | pg
  · simp [byte]
  · have hpg := pageAt_inv hinv ho.symm
    simp only
    step*
    · simp [page_size_val]
    · rw [i1_post, cast_usize, i_post, page_size_val]; show _ < pg.data.val.length; rw [length_data]; omega
    have hi1v : i1.val = a.val % 4096 := by rw [i1_post, cast_usize, i_post, page_size_val]
    have hlt : a.val % 4096 < pg.data.val.length := by rw [length_data]; omega
    have hlt' : a.val % 4096 < pg.mark.val.length := by rw [length_mark]; omega
    have ed := List.getElem?_eq_getElem hlt
    have em := List.getElem?_eq_getElem hlt'
    simp only [Option.bind_some, cellOf, ed, em]
    rw [v_post]; simp only [hi1v]
    cases hb : pg.mark.val[a.val % 4096]
    · have z := hpg.1 _ (by rw [em, hb])
      rw [ed] at z
      simp only [Option.some.injEq] at z
      simp [z, byte]
    · rfl

theorem page_lt (a : U32) : a.val / 4096 < 2 ^ 20 := by have := u32_lt a; omega

/-- jam-lean's page entry for address `a`, through the bridge. -/
theorem perm_bridge (m : memory.Memory) (a : U32) :
    (memoryOf m).pages[a.val / 4096]? = permAt m (a.val / 4096) := by
  rw [pages_getElem?, if_pos (page_lt a)]

/-- The access mode of the page of `a`, through `permOf`, is the bridge's page entry. -/
theorem perm_spec (m : memory.Memory) (a : U32) (hinv : MemInv m) :
    memory.Memory.perm m a ⦃ p => permOf p = permAt m (a.val / 4096) ⦄ := by
  unfold memory.Memory.perm
  have hD := u32_div_lt a
  have hl := hinv.1.1
  simp only [alloc.vec.Vec.length] at hl
  step with dir_of_spec a as ⟨d, hd⟩
  step with alloc.vec.Vec.index_usize_spec as ⟨s, hs⟩
  have e : m.perm_dirs.val[a.val / 4096 / 1024]? = some s := by
    rw [hs, ← hd]; exact List.getElem?_eq_getElem _
  unfold permAt
  rw [e]
  rcases s with _ | pd
  · simp [permOf]
  · simp only
    step with page_in_dir_spec a as ⟨j, hj⟩
    step with Aeneas.Std.Array.index_usize_spec as ⟨p, hp⟩
    rw [← hj, List.getElem?_eq_getElem (by rw [length_perms]; omega), Option.bind_some, hp]

/-- $a \in \mathbb{V}_\mu$. -/
theorem readable_spec (m : memory.Memory) (a : U32) (hinv : MemInv m) :
    memory.Memory.readable m a ⦃ b => b = (memoryOf m).readable a.val ⦄ := by
  unfold memory.Memory.readable
  step with perm_spec m a hinv as ⟨p, hp⟩
  rw [Spec.Pvm.readable_eq, perm_bridge, ← hp]
  cases p <;> simp [permOf]

/-- $a \in \mathbb{V}^\ast_\mu$. -/
theorem writable_spec (m : memory.Memory) (a : U32) (hinv : MemInv m) :
    memory.Memory.writable m a ⦃ b => b = (memoryOf m).writable a.val ⦄ := by
  unfold memory.Memory.writable
  step with perm_spec m a hinv as ⟨p, hp⟩
  rw [Spec.Pvm.writable_eq, perm_bridge, ← hp]
  cases p <;> simp [permOf]

/-- jam-lean's page map after setting the mode of page `p` to `acc`. -/
def setPage (pages : Std.ExtTreeMap Nat PVM.Access compare) (p : Nat) (acc : Option PVM.Access) :
    Std.ExtTreeMap Nat PVM.Access compare :=
  match acc with
  | some x => pages.insert p x
  | none => pages.erase p

theorem setPage_getElem? (pages : Std.ExtTreeMap Nat PVM.Access compare) (p q : Nat)
    (acc : Option PVM.Access) : (setPage pages p acc)[q]? = if q = p then acc else pages[q]? := by
  unfold setPage
  cases acc with
  | none =>
    rw [Std.ExtTreeMap.getElem?_erase]
    by_cases h : q = p
    · subst h; simp
    · rw [if_neg (by rw [Nat.compare_eq_eq]; exact Ne.symm h), if_neg h]
  | some x =>
    rw [Std.ExtTreeMap.getElem?_insert]
    by_cases h : q = p
    · subst h; simp
    · rw [if_neg (by rw [Nat.compare_eq_eq]; exact Ne.symm h), if_neg h]

/-- Whether every entry of a permission array from `k` on is inaccessible. -/
theorem all_none_loop_spec (perms : Aeneas.Std.Array memory.Perm 1024#usize) (k : Usize)
    (hk : k.val ≤ 1024) :
    memory.all_none_loop perms k ⦃ b =>
      (b = true ↔ ∀ j, k.val ≤ j → j < 1024 → (perms.val[j]?).bind permOf = none) ⦄ := by
  unfold memory.all_none_loop
  split
  · rename_i hlt
    have hk' : k.val < 1024 := by scalar_tac
    have hkl : k.val < perms.val.length := by simp; omega
    step with Aeneas.Std.Array.index_usize_spec as ⟨p, hp⟩
    rcases p with _ | _ | _
    · step as ⟨k1, hk1⟩
      step with all_none_loop_spec perms k1 (by scalar_tac) as ⟨b, hb⟩
      rw [hb]
      constructor
      · intro h j hj hj2
        rcases Nat.eq_or_lt_of_le hj with e | e
        · subst e; rw [List.getElem?_eq_getElem hkl, ← hp]; rfl
        · exact h j (by omega) hj2
      · intro h j hj hj2; exact h j (by omega) hj2
    all_goals
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_forall]
      refine ⟨k.val, Nat.le_refl _, hk', ?_⟩
      rw [List.getElem?_eq_getElem hkl, ← hp]; simp [permOf]
  · simp only [WP.spec_ok, true_iff]
    intro j hj hj2; scalar_tac
termination_by 1024 - k.val
decreasing_by scalar_decr_tac

theorem all_none_spec (perms : Aeneas.Std.Array memory.Perm 1024#usize) :
    memory.all_none perms ⦃ b => (b = true ↔ ∀ j, j < 1024 → (perms.val[j]?).bind permOf = none) ⦄ := by
  unfold memory.all_none
  step with all_none_loop_spec perms 0#usize (by simp) as ⟨b, hb⟩
  simpa using hb

/-- The core of `set_page`: permission directory `D` becomes `X`, whose entries are the old ones with
    `acc` at `J`. -/
theorem set_page_core (m m' : memory.Memory) (hinv : MemInv m) (a : U32) (acc : Option PVM.Access)
    (X : memory.Slot memory.PermDir) (hdirs : m'.dirs = m.dirs)
    (hperm : m'.perm_dirs.val = m.perm_dirs.val.set (a.val / 4096 / 1024) X)
    (hX : ∀ j, j < 1024 → permDirCell (some X) j =
      if j = a.val / 4096 % 1024 then acc else permDirCell m.perm_dirs.val[a.val / 4096 / 1024]? j)
    (hXinv : ∀ pd, X = .Full pd → PermDirInv pd) :
    MemInv m' ∧ memoryOf m' = (memoryOf m).setPages (a.val / 4096) 1 acc := by
  have hD := u32_div_lt a
  obtain ⟨⟨hl1, hpi⟩, hl2, hdi⟩ := hinv
  simp only [alloc.vec.Vec.length] at hl1 hl2
  have hDl : a.val / 4096 / 1024 < m.perm_dirs.val.length := by omega
  refine ⟨⟨⟨by simp only [alloc.vec.Vec.length, hperm, List.length_set]; exact hl1, ?_⟩,
    by rw [hdirs]; simpa only [alloc.vec.Vec.length] using hl2, by rw [hdirs]; exact hdi⟩, ?_⟩
  · intro d pd hd
    rw [hperm, List.getElem?_set] at hd
    split at hd
    · simp only [hDl, if_true, Option.some.injEq] at hd; exact hXinv pd hd
    · exact hpi d pd hd
  · rw [Spec.Pvm.setPages_one]
    have eb : (memoryOf m').bytes = (memoryOf m).bytes := by
      simp only [memoryOf, bytesList, cell, pageAt, hdirs]
    have ep : (memoryOf m').pages = setPage (memoryOf m).pages (a.val / 4096) acc := by
      apply Std.ExtTreeMap.ext_getElem?
      intro q
      rw [setPage_getElem?, pages_getElem?, pages_getElem?]
      by_cases hq : q < 2 ^ 20
      · rw [if_pos hq, if_pos hq]
        have hq' : q = 1024 * (q / 1024) + q % 1024 := by omega
        rw [hq', permAt_split _ _ _ (Nat.mod_lt _ (by norm_num)),
          permAt_split _ _ _ (Nat.mod_lt _ (by norm_num)), hperm, List.getElem?_set]
        by_cases hqD : a.val / 4096 / 1024 = q / 1024
        · rw [if_pos hqD, if_pos hDl, hX _ (Nat.mod_lt _ (by norm_num)), ← hqD]
          by_cases hqP : q % 1024 = a.val / 4096 % 1024
          · rw [if_pos hqP, if_pos (by omega)]
          · rw [if_neg hqP, if_neg (by omega)]
        · rw [if_neg hqD, if_neg (by omega)]
      · rw [if_neg hq, if_neg hq, if_neg (by have := page_lt a; omega)]
    cases h1 : memoryOf m'
    cases h2 : memoryOf m
    rw [h1, h2] at eb ep
    simp only at eb ep
    rw [eb, ep]
    rfl

/-- Setting the mode of the page holding `a`: jam-lean's `setPages` for that one page (inserting, or
    erasing for `Perm::None`). -/
theorem set_page_spec (m : memory.Memory) (a : U32) (perm : memory.Perm) (hinv : MemInv m) :
    memory.Memory.set_page m a perm ⦃ m' => MemInv m' ∧
      memoryOf m' = (memoryOf m).setPages (a.val / 4096) 1 (permOf perm) ⦄ := by
  unfold memory.Memory.set_page
  have hD := u32_div_lt a
  have hJ : a.val / 4096 % 1024 < 1024 := Nat.mod_lt _ (by norm_num)
  have hl := hinv.1.1
  simp only [alloc.vec.Vec.length] at hl
  step with dir_of_spec a as ⟨di, hdi⟩
  step with page_in_dir_spec a as ⟨j, hj⟩
  step as ⟨s, back, hs, hback⟩
  have hDl : di.val < m.perm_dirs.val.length := by omega
  have e : m.perm_dirs.val[a.val / 4096 / 1024]? = some s := by
    rw [hs, ← hdi]; exact List.getElem?_eq_getElem _
  rcases s with _ | pd
  · -- no permission directory
    rcases perm with _ | _ | _
    · simp only [WP.spec_ok]
      exact set_page_core m { m with perm_dirs := back .Empty } hinv a _ .Empty rfl
        (by rw [hback, alloc.vec.Vec.set_val_eq, hdi])
        (by intro j' _; rw [e]; simp only [permDirCell]; split <;> rfl)
        (by intro pd h; cases h)
    all_goals
      simp only
      step as ⟨arr, harr⟩
      step as ⟨_x, back1, _hx, hback1⟩
      · rw [hback]; simp only [alloc.vec.Vec.length, alloc.vec.Vec.set_val_eq, List.length_set]; omega
      exact set_page_core m { m with perm_dirs := back1 (.Full { perms := arr }) } hinv a _ (.Full { perms := arr }) rfl
        (by rw [hback1, hback]; simp only [alloc.vec.Vec.set_val_eq, List.set_set, hdi])
        (by
          intro j' hj'
          rw [e]
          simp only [permDirCell]
          rw [harr, Aeneas.Std.Array.set_val_eq, Aeneas.Std.Array.repeat_val, hj, List.getElem?_set]
          by_cases h : j' = a.val / 4096 % 1024
          · subst h
            rw [if_pos rfl, if_pos (by simp only [List.length_replicate]; scalar_tac), if_pos rfl]
            rfl
          · rw [if_neg (Ne.symm h), if_neg h, List.getElem?_replicate]
            split <;> rfl)
        (by
          intro pd h
          cases h
          refine ⟨a.val / 4096 % 1024, ?_⟩
          rw [harr, Aeneas.Std.Array.set_val_eq, Aeneas.Std.Array.repeat_val, hj, List.getElem?_set,
            if_pos rfl, if_pos (by simp only [List.length_replicate]; scalar_tac)]
          exact ⟨_, rfl⟩)
  · -- an allocated permission directory
    simp only
    step as ⟨arr, harr⟩
    step with all_none_spec arr as ⟨b, hb⟩
    have hcells : ∀ j', j' < 1024 → (arr.val[j']?).bind permOf =
        if j' = a.val / 4096 % 1024 then permOf perm else (pd.perms.val[j']?).bind permOf := by
      intro j' _
      rw [harr, Aeneas.Std.Array.set_val_eq, List.getElem?_set, hj]
      by_cases h : j' = a.val / 4096 % 1024
      · subst h; rw [if_pos rfl, if_pos (by rw [length_perms]; exact hJ), if_pos rfl]; rfl
      · rw [if_neg (Ne.symm h), if_neg h]
    split
    · -- every page now inaccessible: free the directory
      rename_i hbt
      step as ⟨_x, back1, _hx, hback1⟩
      · rw [hback]; simp only [alloc.vec.Vec.length, alloc.vec.Vec.set_val_eq, List.length_set]; omega
      exact set_page_core m { m with perm_dirs := back1 .Empty } hinv a _ .Empty rfl
        (by rw [hback1, hback]; simp only [alloc.vec.Vec.set_val_eq, List.set_set, hdi])
        (by
          intro j' hj'
          have := (hb.mp hbt) j' hj'
          rw [hcells j' hj'] at this
          rw [e]
          simp only [permDirCell]
          split
          · rename_i h; rw [h] at this; simp only [if_true] at this; exact this.symm
          · rename_i h; rw [if_neg h] at this; exact this.symm)
        (by intro pd h; cases h)
    · rename_i hbf
      simp only [WP.spec_ok]
      exact set_page_core m { m with perm_dirs := back (.Full { perms := arr }) } hinv a _ (.Full { perms := arr }) rfl
        (by rw [hback, alloc.vec.Vec.set_val_eq, hdi])
        (by intro j' hj'; rw [e]; simp only [permDirCell]; exact hcells j' hj')
        (by
          intro pd' h
          cases h
          have : ¬ ∀ j', j' < 1024 → (arr.val[j']?).bind permOf = none := fun h => hbf (hb.mpr h)
          simp only [not_forall] at this
          obtain ⟨j', _, hne⟩ := this
          rcases hx : (arr.val[j']?).bind permOf with _ | acc
          · exact absurd hx hne
          · exact ⟨j', acc, hx⟩)

/-- The empty RAM. -/
theorem empty_spec : memory.Memory.empty ⦃ m => MemInv m ∧ memoryOf m = PVM.Memory.empty ⦄ := by
  unfold memory.Memory.empty
  step as ⟨i, hi⟩
  step with alloc.vec.from_elem_global_spec (memory.Slot.Insts.CoreCloneClone memory.PermDir.Insts.CoreCloneClone) memory.Slot.Empty i rfl
    as ⟨pds, hp1, hp2⟩
  step as ⟨i1, hi1⟩
  step with alloc.vec.from_elem_global_spec (memory.Slot.Insts.CoreCloneClone memory.Dir.Insts.CoreCloneClone) memory.Slot.Empty i1 rfl
    as ⟨dirs, hd1, hd2⟩
  have hiv : i.val = 1024 := by rw [hi, cast_usize, dir_pages_val]
  have hi1v : i1.val = 1024 := by rw [hi1, cast_usize, dir_pages_val]
  have hpe : ∀ d : Nat, pds.val[d]? = some .Empty ∨ pds.val[d]? = none := by
    intro d; rw [hp1, List.getElem?_replicate]; split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hde : ∀ d : Nat, dirs.val[d]? = some .Empty ∨ dirs.val[d]? = none := by
    intro d; rw [hd1, List.getElem?_replicate]; split
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine ⟨⟨⟨by rw [hp2, hiv], ?_⟩, by rw [hd2, hi1v], ?_⟩, ?_⟩
  · intro d pd h
    rcases hpe d with e | e <;> rw [e] at h <;> cases h
  · intro d dir h
    rcases hde d with e | e <;> rw [e] at h <;> cases h
  · rw [Spec.Pvm.empty_eq]
    have eb : (memoryOf { perm_dirs := pds, dirs := dirs }).bytes = ∅ := by
      apply Std.ExtTreeMap.ext_getElem?; intro i
      show (memoryOf _).bytes[i]? = _
      rw [bytes_getElem?, Std.ExtTreeMap.getElem?_empty]
      split
      · unfold cell pageAt
        rcases hde (i / 4096 / 1024) with e | e <;> simp [e]
      · rfl
    have ep : (memoryOf { perm_dirs := pds, dirs := dirs }).pages = ∅ := by
      apply Std.ExtTreeMap.ext_getElem?; intro p
      show (memoryOf _).pages[p]? = _
      rw [pages_getElem?, Std.ExtTreeMap.getElem?_empty]
      split
      · unfold permAt
        rcases hpe (p / 1024) with e | e <;> simp [e]
      · rfl
    cases hm : memoryOf { perm_dirs := pds, dirs := dirs }
    rw [hm] at eb ep
    simp only at eb ep
    rw [eb, ep]

/-! ## Writes -/

/-- If `m'` has `m`'s page modes and `m`'s entries except `b` at `a`, it is jam-lean's write. -/
theorem write_bridge (m m' : memory.Memory) (A : Nat) (hA : A < 2 ^ 32) (b : UInt8) (hp : m'.perm_dirs = m.perm_dirs)
    (hc : ∀ i, i < 2 ^ 32 → cell m' i = if i = A then some b else cell m i) :
    memoryOf m' = (memoryOf m).write A b := by
  rw [Spec.Pvm.write_eq, Nat.mod_eq_of_lt hA]
  have ep : (memoryOf m').pages = (memoryOf m).pages := by
    simp only [memoryOf, pagesList, permAt, hp]
  have eb : (memoryOf m').bytes = (memoryOf m).bytes.insert A b := by
    apply Std.ExtTreeMap.ext_getElem?; intro i
    rw [bytes_getElem?, Std.ExtTreeMap.getElem?_insert, bytes_getElem?]
    by_cases hi : i < 2 ^ 32
    · rw [if_pos hi, if_pos hi, hc i hi]
      by_cases h : i = A
      · subst h; simp
      · rw [if_neg h, if_neg (by rw [Nat.compare_eq_eq]; exact Ne.symm h)]
    · rw [if_neg hi, if_neg hi, if_neg]
      rw [Nat.compare_eq_eq]; omega
  cases h1 : memoryOf m'
  cases h2 : memoryOf m
  rw [h1, h2] at eb ep
  simp only at eb ep
  rw [eb, ep]

/-- A page update at page `P`, offset `O`: every entry as before except `b` at `4096 P + O`. -/
theorem cell_update (m m' : memory.Memory) (P O : Nat) (pg' : memory.Page) (b : UInt8) (hO : O < 4096)
    (h1 : ∀ p, p ≠ P → pageAt m' p = pageAt m p) (h2 : pageAt m' P = some pg')
    (h3 : ∀ o, o < 4096 → cellOf pg' o = if o = O then some b else (pageAt m P).bind (cellOf · o)) :
    ∀ i, cell m' i = if i = 4096 * P + O then some b else cell m i := by
  intro i
  unfold cell
  by_cases hp : i / 4096 = P
  · rw [hp, h2, Option.bind_some, h3 _ (Nat.mod_lt _ (by norm_num))]
    have : (i % 4096 = O) ↔ (i = 4096 * P + O) := by omega
    by_cases ho : i % 4096 = O
    · rw [if_pos ho, if_pos (this.mp ho)]
    · rw [if_neg ho, if_neg (fun h => ho (this.mpr h))]
  · rw [h1 _ hp, if_neg (by omega)]

/-- The page in a directory slot. -/
def slotPage (s : Option (memory.Slot memory.Page)) : Option memory.Page :=
  match s with
  | some (.Full pg) => some pg
  | _ => none

theorem pageAt_eq (m : memory.Memory) (p : Nat) :
    pageAt m p = match m.dirs.val[p / 1024]? with
      | some (.Full dir) => slotPage dir.pages.val[p % 1024]?
      | _ => none := by
  unfold pageAt slotPage
  rcases m.dirs.val[p / 1024]? with _ | _ | dir
  · rfl
  · rfl
  · rcases dir.pages.val[p % 1024]? with _ | _ | pg <;> rfl

/-- The pages of directory `D` before a write: its slots if allocated, else all empty. -/
def basePages (m : memory.Memory) (D : Nat) : List (memory.Slot memory.Page) :=
  match m.dirs.val[D]? with
  | some (.Full dir) => dir.pages.val
  | _ => List.replicate 1024 .Empty

theorem slotPage_replicate (n j : Nat) :
    slotPage (List.replicate n (.Empty : memory.Slot memory.Page))[j]? = none := by
  rw [List.getElem?_replicate]; split <;> rfl

theorem basePages_slot (m : memory.Memory) (D j : Nat) (hj : j < 1024) :
    slotPage (basePages m D)[j]? = pageAt m (1024 * D + j) := by
  have h1 : (1024 * D + j) / 1024 = D := by omega
  have h2 : (1024 * D + j) % 1024 = j := by omega
  rw [pageAt_eq, h1, h2]
  unfold basePages
  rcases m.dirs.val[D]? with _ | _ | dir
  · exact slotPage_replicate _ _
  · exact slotPage_replicate _ _
  · rfl

/-- The core of `write`: directory `D` now holds `dir'`, whose slots are the old ones (or empty ones)
    with slot `J` holding `pg'`, and `pg'` holds the old entries of page `P` plus `b` at `O`. -/
theorem write_core (m m' : memory.Memory) (hinv : MemInv m) (A : Nat) (hA : A < 2 ^ 32) (b : UInt8) (dir' : memory.Dir)
    (pg' : memory.Page) (hperms : m'.perm_dirs = m.perm_dirs)
    (hdirs : m'.dirs.val = m.dirs.val.set (A / 4096 / 1024) (.Full dir'))
    (hpages : dir'.pages.val = (basePages m (A / 4096 / 1024)).set (A / 4096 % 1024) (.Full pg'))
    (hpg : PageInv pg')
    (hcell : ∀ o, o < 4096 → cellOf pg' o =
      if o = A % 4096 then some b else (pageAt m (A / 4096)).bind (cellOf · o)) :
    MemInv m' ∧ ∀ i, i < 2 ^ 32 → cell m' i = if i = A then some b else cell m i := by
  have hD : A / 4096 / 1024 < 1024 := by omega
  have hJ : A / 4096 % 1024 < 1024 := Nat.mod_lt _ (by norm_num)
  obtain ⟨hl1, hl2, hdi⟩ := hinv
  simp only [alloc.vec.Vec.length] at hl1 hl2
  have hDl : A / 4096 / 1024 < m.dirs.val.length := by omega
  -- the old directory's slots
  have hbase_len : (basePages m (A / 4096 / 1024)).length = 1024 := by
    unfold basePages
    rcases h : m.dirs.val[A / 4096 / 1024]? with _ | _ | dir
    · simp only [List.length_replicate]
    · simp only [List.length_replicate]
    · have := (hdi _ dir h).1; simpa only [alloc.vec.Vec.length] using this
  have hbase_inv : ∀ (j : Nat) pg0, (basePages m (A / 4096 / 1024))[j]? = some (.Full pg0) → PageInv pg0 := by
    intro j pg0 hj
    unfold basePages at hj
    rcases h : m.dirs.val[A / 4096 / 1024]? with _ | _ | dir <;> simp only [h] at hj
    · rw [List.getElem?_replicate] at hj; split at hj <;> cases hj
    · rw [List.getElem?_replicate] at hj; split at hj <;> cases hj
    · exact (hdi _ dir h).2.1 j pg0 hj
  have hdir' : DirInv dir' := by
    refine ⟨?_, ?_, ⟨A / 4096 % 1024, pg', ?_⟩⟩
    · simp only [alloc.vec.Vec.length, hpages, List.length_set, hbase_len]
    · intro j pg0 hj
      rw [hpages, List.getElem?_set] at hj
      split at hj
      · rename_i hjJ
        rw [if_pos (by rw [hbase_len]; omega)] at hj
        cases hj; exact hpg
      · exact hbase_inv j pg0 hj
    · rw [hpages, List.getElem?_set, if_pos rfl, if_pos (by rw [hbase_len]; exact hJ)]
  refine ⟨⟨by unfold PermsInv; rw [hperms]; exact hl1,
    by simp only [alloc.vec.Vec.length, hdirs, List.length_set]; exact hl2, ?_⟩, ?_⟩
  · intro d dir0 hd
    rw [hdirs, List.getElem?_set] at hd
    split at hd
    · simp only [hDl, if_true, Option.some.injEq, memory.Slot.Full.injEq] at hd; subst hd; exact hdir'
    · exact hdi d dir0 hd
  · intro i _
    have hP : A / 4096 = 1024 * (A / 4096 / 1024) + A / 4096 % 1024 := by omega
    have := cell_update m m' (A / 4096) (A % 4096) pg' b (Nat.mod_lt _ (by norm_num))
      (fun p hp => by
        rw [pageAt_eq m' p, hdirs, List.getElem?_set]
        by_cases hpD : A / 4096 / 1024 = p / 1024
        · rw [if_pos hpD, if_pos hDl]
          simp only
          rw [hpages, List.getElem?_set, if_neg (by omega), hpD,
            basePages_slot m _ _ (Nat.mod_lt _ (by norm_num))]
          congr 1; omega
        · rw [if_neg hpD]; exact (pageAt_eq m p).symm)
      (by
        rw [pageAt_eq, hdirs, List.getElem?_set, if_pos rfl, if_pos hDl]
        simp only
        rw [hpages, List.getElem?_set, if_pos rfl, if_pos (by rw [hbase_len]; exact hJ)]
        rfl)
      hcell i
    rw [this, show 4096 * (A / 4096) + A % 4096 = A by omega]

/-- Writing `v` at offset `O` of a page: the entry at `O` becomes `v`, the others stay, and unmarked
    octets stay 0. -/
theorem page_set (pg pg' : memory.Page) (O : Nat) (v : U8) (hO : O < 4096)
    (hz : ∀ o : Nat, pg.mark.val[o]? = some false → pg.data.val[o]? = some 0#u8)
    (hd : pg'.data.val = pg.data.val.set O v) (hm : pg'.mark.val = pg.mark.val.set O true) :
    (∀ o, cellOf pg' o = if o = O then some (byte v) else cellOf pg o) ∧ PageInv pg' := by
  have hOd : O < pg.data.val.length := by rw [length_data]; exact hO
  have hOm : O < pg.mark.val.length := by rw [length_mark]; exact hO
  refine ⟨fun o => ?_, ⟨fun o ho => ?_, ⟨O, ?_⟩⟩⟩
  · unfold cellOf
    rw [hd, hm, List.getElem?_set, List.getElem?_set]
    by_cases h : O = o
    · subst h; rw [if_pos rfl, if_pos hOm, if_pos rfl, if_pos hOd, if_pos rfl]
    · rw [if_neg h, if_neg h, if_neg (Ne.symm h)]
  · rw [hm, List.getElem?_set] at ho
    rw [hd, List.getElem?_set]
    by_cases h : O = o
    · subst h; rw [if_pos rfl, if_pos hOm] at ho; cases ho
    · rw [if_neg h] at ho ⊢; exact hz o ho
  · rw [hm, List.getElem?_set, if_pos rfl, if_pos hOm]

/-- A page with nothing written. -/
def blankPage : memory.Page := { data := Array.repeat 4096#usize 0#u8, mark := Array.repeat 4096#usize false }

theorem cellOf_blank (o : Nat) : cellOf blankPage o = none := by
  unfold cellOf blankPage
  simp only [Aeneas.Std.Array.repeat_val]
  rw [List.getElem?_replicate]
  split
  · rename_i h _; split at h <;> cases h
  · rfl

theorem blank_zero : ∀ o : Nat, blankPage.mark.val[o]? = some false → blankPage.data.val[o]? = some 0#u8 := by
  intro o ho
  unfold blankPage at *
  simp only [Aeneas.Std.Array.repeat_val] at *
  rw [List.getElem?_replicate] at ho ⊢
  split at ho
  · rw [if_pos (by assumption)]
  · cases ho

theorem new_page_spec (o : Usize) (v : U8) (ho : o.val < 4096) :
    memory.new_page o v ⦃ pg => pg.data.val = blankPage.data.val.set o.val v ∧
      pg.mark.val = blankPage.mark.val.set o.val true ⦄ := by
  unfold memory.new_page
  step*
  rw [a2_post, a3_post, Aeneas.Std.Array.set_val_eq, Aeneas.Std.Array.set_val_eq]
  exact ⟨rfl, rfl⟩

theorem new_dir_spec : memory.new_dir ⦃ d => d.pages.val = List.replicate 1024 .Empty ⦄ := by
  unfold memory.new_dir
  step as ⟨i, hi⟩
  step with alloc.vec.from_elem_global_spec (memory.Slot.Insts.CoreCloneClone memory.Page.Insts.CoreCloneClone) memory.Slot.Empty i rfl
    as ⟨v, hv, _⟩
  rw [hv, hi, cast_usize, dir_pages_val]

section WriteSpec

attribute [local step] new_dir_spec new_page_spec dir_of_spec page_in_dir_spec

/-- $\mu'^\circlearrowleft_a = v$, exactly (an explicit entry, as jam-lean's `write`). -/
theorem write_spec (m : memory.Memory) (a : U32) (v : U8) (hinv : MemInv m) :
    memory.Memory.write m a v ⦃ m' => MemInv m' ∧ memoryOf m' = (memoryOf m).write a.val (byte v) ⦄ := by
  unfold memory.Memory.write
  have hD := u32_div_lt a
  have hl2 := hinv.2.1
  simp only [alloc.vec.Vec.length] at hl2
  step*
  all_goals first
    | (simp [page_size_val]; done)
    | (rw [o_post, cast_usize, i_post, page_size_val]; omega)
    | (simp only [alloc.vec.Vec.length, alloc.vec.Vec.set_val_eq, List.length_set, List.length_replicate, *]; omega)
    | (rw [index_mut_back_post]; simp only [alloc.vec.Vec.length, alloc.vec.Vec.set_val_eq, List.length_set]; omega)
    | (show _ < pg.data.val.length; rw [length_data, o_post, cast_usize, i_post, page_size_val]; omega)
    | (show _ < pg.mark.val.length; rw [length_mark, o_post, cast_usize, i_post, page_size_val]; omega)
    | (have hdi : DirInv d := hinv.2.2 i1.val d (by
          rw [List.getElem?_eq_getElem (by omega), ← s_post, ‹s = .Full d›])
       have := hdi.1
       simp only [alloc.vec.Vec.length] at this
       first
         | (show _ < d.pages.val.length; omega)
         | (rw [index_mut_back1_post]; simp only [alloc.vec.Vec.length, alloc.vec.Vec.set_val_eq, List.length_set]; omega))
    | skip
  all_goals
    have hO : o.val = a.val % 4096 := by rw [o_post, cast_usize, i_post, page_size_val]
    have hDi : a.val / 4096 / 1024 = i1.val := i1_post.symm
    have hJi : a.val / 4096 % 1024 = j.val := j_post.symm
  · -- a new directory
    have hent : m.dirs.val[a.val / 4096 / 1024]? = some .Empty := by
      rw [hDi, List.getElem?_eq_getElem (by omega), ← s_post, ‹s = .Empty›]
    obtain ⟨hc, hp⟩ := page_set blankPage p o.val v (by omega) blank_zero p_post p_post1
    have hcore := write_core m { perm_dirs := m.perm_dirs, dirs := index_mut_back2 (.Full { pages := index_mut_back1 (.Full p) }) } hinv a.val (u32_lt a) (byte v) { pages := index_mut_back1 (.Full p) } p rfl
      (by rw [index_mut_back2_post, index_mut_back_post]
          simp only [alloc.vec.Vec.set_val_eq, List.set_set, hDi])
      (by rw [index_mut_back1_post]
          simp only [alloc.vec.Vec.set_val_eq, d_post, hJi]
          unfold basePages; rw [hent])
      hp
      (by intro o' _; rw [hc, hO, cellOf_blank, pageAt_eq, hent]; rfl)
    exact ⟨hcore.1, write_bridge m _ a.val (u32_lt a) (byte v) rfl hcore.2⟩
  · -- a new page in an existing directory
    have hent : m.dirs.val[a.val / 4096 / 1024]? = some (.Full d) := by
      rw [hDi, List.getElem?_eq_getElem (by omega), ← s_post, ‹s = .Full d›]
    have hdl := (hinv.2.2 _ d hent).1
    simp only [alloc.vec.Vec.length] at hdl
    have hsl : d.pages.val[a.val / 4096 % 1024]? = some .Empty := by
      rw [hJi, List.getElem?_eq_getElem (by omega), ← s1_post, ‹s1 = .Empty›]
    obtain ⟨hc, hp⟩ := page_set blankPage p o.val v (by omega) blank_zero p_post p_post1
    have hcore := write_core m { perm_dirs := m.perm_dirs, dirs := index_mut_back (.Full { pages := index_mut_back2 (.Full p) }) } hinv a.val (u32_lt a) (byte v) { pages := index_mut_back2 (.Full p) } p rfl
      (by rw [index_mut_back_post]
          simp only [alloc.vec.Vec.set_val_eq, hDi])
      (by rw [index_mut_back2_post, index_mut_back1_post]
          simp only [alloc.vec.Vec.set_val_eq, List.set_set, hJi]
          unfold basePages; rw [hent])
      hp
      (by intro o' _; rw [hc, hO, cellOf_blank, pageAt_eq, hent]; simp only; unfold slotPage; rw [hsl]; rfl)
    exact ⟨hcore.1, write_bridge m _ a.val (u32_lt a) (byte v) rfl hcore.2⟩
  · -- an existing page
    have hent : m.dirs.val[a.val / 4096 / 1024]? = some (.Full d) := by
      rw [hDi, List.getElem?_eq_getElem (by omega), ← s_post, ‹s = .Full d›]
    have hdl := (hinv.2.2 _ d hent).1
    simp only [alloc.vec.Vec.length] at hdl
    have hsl : d.pages.val[a.val / 4096 % 1024]? = some (.Full pg) := by
      rw [hJi, List.getElem?_eq_getElem (by omega), ← s1_post, ‹s1 = .Full pg›]
    have hpgA : pageAt m (a.val / 4096) = some pg := by
      rw [pageAt_eq, hent]; simp only; unfold slotPage; rw [hsl]
    obtain ⟨hc, hp⟩ := page_set pg { data := a1, mark := a2 } o.val v (by omega)
      (pageAt_inv hinv hpgA).1 (by rw [a1_post, Aeneas.Std.Array.set_val_eq])
      (by rw [a2_post, Aeneas.Std.Array.set_val_eq])
    have hcore := write_core m { perm_dirs := m.perm_dirs, dirs := index_mut_back (.Full { pages := index_mut_back1 (.Full { data := a1, mark := a2 }) }) } hinv a.val (u32_lt a) (byte v)
      { pages := index_mut_back1 (.Full { data := a1, mark := a2 }) } _ rfl
      (by rw [index_mut_back_post]
          simp only [alloc.vec.Vec.set_val_eq, hDi])
      (by rw [index_mut_back1_post]
          simp only [alloc.vec.Vec.set_val_eq, hJi]
          unfold basePages; rw [hent])
      hp
      (by intro o' _; rw [hc, hO, hpgA]; rfl)
    exact ⟨hcore.1, write_bridge m _ a.val (u32_lt a) (byte v) rfl hcore.2⟩

end WriteSpec

/-! ## Multi-octet reads, loads and stores -/

/-- The address `a + k` (wrapping), as computed by the loops. -/
theorem addr_val (a : U32) (k : Usize) :
    (core.num.U32.wrapping_add a (UScalar.cast .U32 k)).val = (a.val + k.val) % 2 ^ 32 := by
  simp only [core.num.U32.wrapping_add_val_eq, UScalar.cast_val_eq, UScalarTy.numBits,
    UScalar.size]
  norm_num

theorem read_n_loop_spec (m : memory.Memory) (a : U32) (n : Usize) (out : alloc.vec.Vec U8) (k : Usize)
    (hinv : MemInv m) (hk : k.val ≤ n.val) (hfit : out.length + (n.val - k.val) ≤ Usize.max) :
    memory.Memory.read_n_loop m a n out k ⦃ out' => out'.val.map byte = out.val.map byte ++
      (List.range' k.val (n.val - k.val)).map fun j => (memoryOf m).read (a.val + j) ⦄ := by
  unfold memory.Memory.read_n_loop
  split
  · step*
    step with read_spec m i1 hinv as ⟨i2, hi2⟩
    step with alloc.vec.Vec.push_spec out i2 (by scalar_tac) as ⟨out1, out1_post⟩
    step as ⟨k1, k1_post⟩
    step with read_n_loop_spec m a n out1 k1 hinv (by scalar_tac) (by scalar_tac) as ⟨r, hr⟩
    rw [hr, out1_post]
    have hrange : List.range' k.val (n.val - k.val) = k.val :: List.range' k1.val (n.val - k1.val) := by
      rw [show n.val - k.val = (n.val - k1.val) + 1 by scalar_tac, List.range'_succ, k1_post]
    have hrd : byte i2 = (memoryOf m).read (a.val + k.val) := by
      rw [hi2, i1_post, i_post, addr_val, ← Spec.Pvm.read_mod, Nat.mod_mod, Spec.Pvm.read_mod]
    simp [hrange, hrd]
  · simp only [WP.spec_ok]
    have : n.val - k.val = 0 := by scalar_tac
    simp [this]
termination_by n.val - k.val
decreasing_by scalar_decr_tac

/-- $\mu^\circlearrowleft_{a \dots + n}$, appended to `out`. -/
theorem read_n_spec (m : memory.Memory) (a : U32) (n : Usize) (out : alloc.vec.Vec U8) (hinv : MemInv m)
    (hfit : out.length + n.val ≤ Usize.max) :
    memory.Memory.read_n m a n out ⦃ out' =>
      out'.val.map byte = out.val.map byte ++ (memoryOf m).readN a.val n.val ⦄ := by
  unfold memory.Memory.read_n
  step with read_n_loop_spec m a n out 0#usize hinv (by simp) (by simpa using hfit) as ⟨r, hr⟩
  rw [hr, Spec.Pvm.readN_eq, List.range_eq_range']
  simp

theorem mul256_lt {x b P : Nat} (hx : x < P) (hb : b < 256) : x * 256 + b < P * 256 := by omega

theorem load_loop1_spec (m : memory.Memory) (a : U32) (x : U64) (k : Usize) (hinv : MemInv m)
    (hk : k.val ≤ 8) (hx : x.val < 256 ^ (8 - k.val)) :
    memory.Memory.load_loop1 m a x k ⦃ r =>
      r.val = x.val * 256 ^ k.val + PVM.Num.decodeLE ((memoryOf m).readN a.val k.val) ⦄ := by
  unfold memory.Memory.load_loop1
  split
  · step as ⟨k1, hk1⟩
    have hpow : 256 ^ (8 - k.val) * 256 = 256 ^ (8 - k1.val) := by
      rw [← Nat.pow_succ]; congr 1; scalar_tac
    have hle : 256 ^ (8 - k1.val) ≤ 2 ^ 64 := by
      rw [show (2 : Nat) ^ 64 = 256 ^ 8 by norm_num]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hmul : x.val * 256 < 256 ^ (8 - k1.val) := by rw [← hpow]; omega
    step as ⟨xi, hxi⟩
    step*
    step with read_spec m i2 hinv as ⟨b, hb⟩
    have hbv : b.val < 256 := by scalar_tac
    have hb' : b.val = ((memoryOf m).read (a.val + k1.val)).toNat := by
      rw [← byte_toNat, hb, i2_post, i1_post, addr_val, Spec.Pvm.read_mod]
    step as ⟨i4, hi4⟩
    step as ⟨x1, hx1⟩
    have hi4' : i4.val = b.val := by
      rw [hi4, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
    have hx1' : x1.val = x.val * 256 + b.val := by rw [hx1, hxi, hi4']
    have hbound0 : x.val * 256 + b.val < 256 ^ (8 - k.val) * 256 := mul256_lt hx hbv
    have hbound : x.val * 256 + b.val < 256 ^ (8 - k1.val) :=
      calc x.val * 256 + b.val < 256 ^ (8 - k.val) * 256 := hbound0
        _ = 256 ^ (8 - k1.val) := hpow
    step with load_loop1_spec m a x1 k1 hinv (by omega) (by rw [hx1']; exact hbound) as ⟨r, hr⟩
    rw [hr, hx1', show k.val = k1.val + 1 by omega, Spec.Pvm.readN_succ_right,
      Spec.Pvm.decodeLE_append_single, Spec.Pvm.length_readN, ← hb', Nat.pow_succ]
    ring
  · simp only [WP.spec_ok]
    have : k.val = 0 := by scalar_tac
    simp [this, Spec.Pvm.readN_zero, Spec.Pvm.decodeLE_nil]
termination_by k.val
decreasing_by scalar_decr_tac

theorem store_loop0_spec (m : memory.Memory) (a : U32) (n k : Usize) (x : U64) (hinv : MemInv m)
    (hk : k.val ≤ n.val) :
    memory.Memory.store_loop0 m a n k x ⦃ m' => MemInv m' ∧
      memoryOf m' = (memoryOf m).writeN (a.val + k.val) (PVM.Num.encodeLE (n.val - k.val) x.val) ⦄ := by
  unfold memory.Memory.store_loop0
  split
  · step*
    step with write_spec m i1 i3 hinv as ⟨m1, hm1, hw⟩
    step as ⟨x1, hx1⟩
    step as ⟨k1, hk1⟩
    step with store_loop0_spec m1 a n k1 x1 hm1 (by scalar_tac) as ⟨r, hr, hrw⟩
    refine ⟨hr, ?_⟩
    have hbyte : byte i3 = UInt8.ofNat (x.val % 256) := by
      simp only [byte, i3_post, UScalar.cast_val_eq, UScalarTy.numBits, i2_post]
      simp
    have ha : i1.val = (a.val + k.val) % 2 ^ 32 := by rw [i1_post, i_post, addr_val]
    rw [hrw, hw, hbyte, ha, Spec.Pvm.write_mod, hx1, hk1,
      show n.val - k.val = (n.val - (k.val + 1)) + 1 by scalar_tac, Spec.Pvm.encodeLE_succ,
      Spec.Pvm.writeN_cons, Nat.add_assoc]
  · simp only [WP.spec_ok]
    have : n.val - k.val = 0 := by scalar_tac
    simp [this, Spec.Pvm.encodeLE_zero, hinv]
termination_by n.val - k.val
decreasing_by scalar_decr_tac


theorem store_loop1_spec (m : memory.Memory) (a : U32) (n k : Usize) (x : U64) (hinv : MemInv m)
    (hk : k.val ≤ n.val) :
    memory.Memory.store_loop1 m a n k x ⦃ m' => MemInv m' ∧
      memoryOf m' = (memoryOf m).writeN (a.val + k.val) (PVM.Num.encodeLE (n.val - k.val) x.val) ⦄ := by
  unfold memory.Memory.store_loop1
  split
  · step*
    step with write_spec m i1 i3 hinv as ⟨m1, hm1, hw⟩
    step as ⟨x1, hx1⟩
    step as ⟨k1, hk1⟩
    step with store_loop1_spec m1 a n k1 x1 hm1 (by scalar_tac) as ⟨r, hr, hrw⟩
    refine ⟨hr, ?_⟩
    have hbyte : byte i3 = UInt8.ofNat (x.val % 256) := by
      simp only [byte, i3_post, UScalar.cast_val_eq, UScalarTy.numBits, i2_post]
      simp
    have ha : i1.val = (a.val + k.val) % 2 ^ 32 := by rw [i1_post, i_post, addr_val]
    rw [hrw, hw, hbyte, ha, Spec.Pvm.write_mod, hx1, hk1,
      show n.val - k.val = (n.val - (k.val + 1)) + 1 by scalar_tac, Spec.Pvm.encodeLE_succ,
      Spec.Pvm.writeN_cons, Nat.add_assoc]
  · simp only [WP.spec_ok]
    have : n.val - k.val = 0 := by scalar_tac
    simp [this, Spec.Pvm.encodeLE_zero, hinv]
termination_by n.val - k.val
decreasing_by scalar_decr_tac


theorem store_loop3_spec (m : memory.Memory) (a : U32) (n k : Usize) (x : U64) (hinv : MemInv m)
    (hk : k.val ≤ n.val) :
    memory.Memory.store_loop3 m a n k x ⦃ m' => MemInv m' ∧
      memoryOf m' = (memoryOf m).writeN (a.val + k.val) (PVM.Num.encodeLE (n.val - k.val) x.val) ⦄ := by
  unfold memory.Memory.store_loop3
  split
  · step*
    step with write_spec m i1 i3 hinv as ⟨m1, hm1, hw⟩
    step as ⟨x1, hx1⟩
    step as ⟨k1, hk1⟩
    step with store_loop3_spec m1 a n k1 x1 hm1 (by scalar_tac) as ⟨r, hr, hrw⟩
    refine ⟨hr, ?_⟩
    have hbyte : byte i3 = UInt8.ofNat (x.val % 256) := by
      simp only [byte, i3_post, UScalar.cast_val_eq, UScalarTy.numBits, i2_post]
      simp
    have ha : i1.val = (a.val + k.val) % 2 ^ 32 := by rw [i1_post, i_post, addr_val]
    rw [hrw, hw, hbyte, ha, Spec.Pvm.write_mod, hx1, hk1,
      show n.val - k.val = (n.val - (k.val + 1)) + 1 by scalar_tac, Spec.Pvm.encodeLE_succ,
      Spec.Pvm.writeN_cons, Nat.add_assoc]
  · simp only [WP.spec_ok]
    have : n.val - k.val = 0 := by scalar_tac
    simp [this, Spec.Pvm.encodeLE_zero, hinv]
termination_by n.val - k.val
decreasing_by scalar_decr_tac

/-! ## The memory-access exception -/

/-- The exception for the first inaccessible offset, as `memoryException_range` gives it. -/
def firstException (μ : PVM.Memory) (w : Bool) (S n : Nat) : Option (Option Nat) :=
  match (List.range n).find? (fun j => !Spec.Pvm.accessible μ w ((S + j) % 2 ^ 32)) with
  | none => none
  | some j => Spec.Pvm.exceptionAt ((S + j) % 2 ^ 32)

theorem accessible_spec (m : memory.Memory) (w : Bool) (a : U32) (hinv : MemInv m) :
    (if w then memory.Memory.writable m a else memory.Memory.readable m a) ⦃ b =>
      b = Spec.Pvm.accessible (memoryOf m) w a.val ⦄ := by
  cases w
  · simp only [Bool.false_eq_true, if_false, Spec.Pvm.accessible]; exact readable_spec m a hinv
  · simp only [if_true, Spec.Pvm.accessible]; exact writable_spec m a hinv

theorem find?_range_none {p : Nat → Bool} {n : Nat} (h : ∀ j, j < n → p j = false) :
    (List.range n).find? p = none := by
  rw [List.find?_eq_none]; intro x hx; simp only [List.mem_range] at hx; simp [h x hx]

theorem find?_range_some {p : Nat → Bool} {n k : Nat} (hk : k < n) (hp : p k = true)
    (h : ∀ j, j < k → p j = false) : (List.range n).find? p = some k := by
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨hp, k, by simpa using hk, by simp, fun j hj => ?_⟩
  simp [h j hj]

theorem memory_exception_loop_spec (m : memory.Memory) (start n : U64) (w : Bool) (k : U64)
    (hinv : MemInv m) (hk : k.val ≤ 2 ^ 32 + 4096)
    (hpre : ∀ j, j < k.val → j < n.val → Spec.Pvm.accessible (memoryOf m) w ((start.val + j) % 2 ^ 32)) :
    memory.Memory.memory_exception_loop m start n w k ⦃ c =>
      memCheckOf c = firstException (memoryOf m) w start.val n.val ⦄ := by
  unfold memory.Memory.memory_exception_loop
  split
  · step*
    · -- k < 2^32: test the address a = start + k
      have hi : i.val = 2 ^ 32 := by rw [i_post]; simp [U64.size, U64.numBits]
      have ha : a.val = (start.val + k.val) % 2 ^ 32 := by
        rw [a_post, UScalar.cast_val_eq, i1_post, core.num.U64.wrapping_add_val_eq]
        simp only [UScalarTy.numBits, UScalar.size, U64.size]
        omega
      step with accessible_spec m w a hinv as ⟨ok1, hok⟩
      have hpg : memory.PAGE_SIZE.val = 4096 := page_size_val
      split
      · -- accessible: skip to the next page
        step*
        intro j hj hjn
        by_cases hjk : j < k.val
        · exact hpre j hjk hjn
        · have hacc : Spec.Pvm.accessible (memoryOf m) w a.val = true := by rw [← hok]; assumption
          rw [← hacc]
          apply Spec.Pvm.accessible_of_page
          scalar_tac
      · -- inaccessible: k is the first inaccessible offset
        have hfind : (List.range n.val).find?
            (fun j => !Spec.Pvm.accessible (memoryOf m) w ((start.val + j) % 2 ^ 32)) = some k.val := by
          apply find?_range_some (by scalar_tac)
          · rw [← ha, ← hok]; simp_all
          · intro j hj; simpa using hpre j hj (by scalar_tac)
        unfold firstException
        rw [hfind]
        dsimp only
        rw [← ha]
        step*
        all_goals
          have h16 : i2.val = 65536 := by rw [i2_post]; simp [U32.size, U32.numBits]
          simp only [memCheckOf, Spec.Pvm.exceptionAt]
        · rw [if_pos (by scalar_tac)]
        · rw [if_neg (by scalar_tac)]
          have h5 : i5.val = a.val / 4096 * 4096 := by
            rw [i5_post, UScalar.cast_val_eq, i4_post, i3_post, hpg]
            exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; scalar_tac)
          rw [h5, Nat.mul_comm]
    · -- k ≥ 2^32: every address has been checked
      have hi : i.val = 2 ^ 32 := by rw [i_post]; simp [U64.size, U64.numBits]
      unfold firstException
      rw [find?_range_none]
      · rfl
      · intro j hj
        have := hpre (j % 2 ^ 32) (by scalar_tac) (by omega)
        rw [show (start.val + j % 2 ^ 32) % 2 ^ 32 = (start.val + j) % 2 ^ 32 by omega] at this
        simpa using this
  · -- k ≥ n: every offset has been checked
    simp only [WP.spec_ok]
    unfold firstException
    rw [find?_range_none]
    · rfl
    · intro j hj; simpa using hpre j (by scalar_tac) hj
termination_by 2 ^ 32 + 4096 - k.val
decreasing_by all_goals scalar_decr_tac

/-- $\varepsilon^\mu$ (GP eq. (A.9)) for the indices `A, …, A + n − 1`, all read (`w = false`) or all
    written (`w = true`), where `start` is `A mod 2^64`. `A` is jam-lean's raw index (a register plus an
    immediate, possibly beyond $2^{64}$); every instruction of jam-lean's `exec` reads or writes one such
    range and never both. -/
theorem memory_exception_spec (m : memory.Memory) (start n : U64) (w : Bool) (A : Nat)
    (hA : start.val = A % 2 ^ 64) (hinv : MemInv m) :
    memory.Memory.memory_exception m start n w ⦃ c => memCheckOf c =
      PVM.memoryException (memoryOf m) (if w then [] else PVM.Exec.indices A n.val)
        (if w then PVM.Exec.indices A n.val else []) ⦄ := by
  unfold memory.Memory.memory_exception
  step with memory_exception_loop_spec m start n w 0#u64 hinv (by simp) (by simp) as ⟨c, hc⟩
  rw [hc, Spec.Pvm.memoryException_range]
  unfold firstException
  have hmod : ∀ j, (start.val + j) % 2 ^ 32 = (A + j) % 2 ^ 32 := by intro j; rw [hA]; omega
  simp only [hmod]
  rfl


/-! ## Loads -/

/-- jam-lean's octet at address `i < 2^32`, through the bridge. -/
theorem read_nat (m : memory.Memory) (i : Nat) (hi : i < 2 ^ 32) :
    (memoryOf m).read i = ((pageAt m (i / 4096)).bind fun pg => cellOf pg (i % 4096)).getD 0 := by
  rw [Spec.Pvm.read_eq, Nat.mod_eq_of_lt hi, Std.ExtTreeMap.getD_eq_getD_getElem?, bytes_getElem?,
    if_pos hi]
  rfl

/-- An allocated page's octet at `o`: its entry if marked, else 0, which is what `data` holds. -/
theorem cellOf_getD (pg : memory.Page) (hpg : PageInv pg) (o : Nat) (ho : o < 4096) :
    (cellOf pg o).getD 0 = byte (pg.data.val[o]'(by rw [length_data]; exact ho)) := by
  have hlt : o < pg.data.val.length := by rw [length_data]; exact ho
  have hlt' : o < pg.mark.val.length := by rw [length_mark]; exact ho
  have ed := List.getElem?_eq_getElem hlt
  have em := List.getElem?_eq_getElem hlt'
  simp only [cellOf, ed, em]
  cases hb : pg.mark.val[o]
  · have z := hpg.1 _ (by rw [em, hb])
    rw [ed] at z
    simp only [Option.some.injEq] at z
    simp [z, byte]
  · rfl

theorem decodeLE_readN_zero (μ : PVM.Memory) (a n : Nat) (h : ∀ j, j < n → μ.read (a + j) = 0) :
    PVM.Num.decodeLE (μ.readN a n) = 0 := by
  induction n generalizing a with
  | zero => rw [Spec.Pvm.readN_zero, Spec.Pvm.decodeLE_nil]
  | succ n ih =>
    rw [Spec.Pvm.readN_succ, Spec.Pvm.decodeLE_cons, ih (a + 1)]
    · have := h 0 (by omega); simp only [Nat.add_zero] at this; simp [this]
    · intro j hj; have := h (j + 1) (by omega); rwa [show a + (j + 1) = a + 1 + j by omega] at this

theorem load_loop0_spec (m : memory.Memory) (a : U32) (o : Usize) (x : U64) (k : Usize) (pg : memory.Page)
    (hk : k.val ≤ 8) (hx : x.val < 256 ^ (8 - k.val)) (hok : o.val + k.val ≤ 4096)
    (H : ∀ j (hj : j < k.val), byte (pg.data.val[o.val + j]'(by rw [length_data]; omega)) =
      (memoryOf m).read (a.val + j)) :
    memory.Memory.load_loop0 o x k pg ⦃ r =>
      r.val = x.val * 256 ^ k.val + PVM.Num.decodeLE ((memoryOf m).readN a.val k.val) ⦄ := by
  unfold memory.Memory.load_loop0
  split
  · step as ⟨k1, hk1⟩
    have hpow : 256 ^ (8 - k.val) * 256 = 256 ^ (8 - k1.val) := by
      rw [← Nat.pow_succ]; congr 1; scalar_tac
    have hle : 256 ^ (8 - k1.val) ≤ 2 ^ 64 := by
      rw [show (2 : Nat) ^ 64 = 256 ^ 8 by norm_num]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hmul : x.val * 256 < 256 ^ (8 - k1.val) := by rw [← hpow]; omega
    step as ⟨xi, hxi⟩
    step as ⟨i1, hi1⟩
    step with Aeneas.Std.Array.index_usize_spec as ⟨b, hb⟩
    have hbv : b.val < 256 := by scalar_tac
    have hb' : b.val = ((memoryOf m).read (a.val + k1.val)).toNat := by
      rw [← byte_toNat, ← H k1.val (by omega), hb]
      simp only [hi1]
    step as ⟨i4, hi4⟩
    step as ⟨x1, hx1⟩
    have hi4' : i4.val = b.val := by
      rw [hi4, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
    have hx1' : x1.val = x.val * 256 + b.val := by rw [hx1, hxi, hi4']
    have hbound0 : x.val * 256 + b.val < 256 ^ (8 - k.val) * 256 := mul256_lt hx hbv
    have hbound : x.val * 256 + b.val < 256 ^ (8 - k1.val) :=
      calc x.val * 256 + b.val < 256 ^ (8 - k.val) * 256 := hbound0
        _ = 256 ^ (8 - k1.val) := hpow
    step with load_loop0_spec m a o x1 k1 pg (by omega) (by rw [hx1']; exact hbound) (by omega)
      (fun j hj => H j (by omega)) as ⟨r, hr⟩
    rw [hr, hx1', show k.val = k1.val + 1 by omega, Spec.Pvm.readN_succ_right,
      Spec.Pvm.decodeLE_append_single, Spec.Pvm.length_readN, ← hb', Nat.pow_succ]
    ring
  · simp only [WP.spec_ok]
    have : k.val = 0 := by scalar_tac
    simp [this, Spec.Pvm.readN_zero, Spec.Pvm.decodeLE_nil]
termination_by k.val
decreasing_by scalar_decr_tac

/-- A load of `n ≤ 8` octets: $\mathcal{E}_n^{-1}(\mu^\circlearrowleft_{a \dots + n})$, on both paths (within
    one page, from the page's array; otherwise octet by octet). -/
theorem load_spec (m : memory.Memory) (a : U32) (n : Usize) (hinv : MemInv m) (hn : n.val ≤ 8) :
    memory.Memory.load m a n ⦃ r => r.val = PVM.Num.decodeLE ((memoryOf m).readN a.val n.val) ⦄ := by
  unfold memory.Memory.load
  step*
  · simp [page_size_val]
  · rw [o_post, i1_post, cast_usize, cast_usize, i_post, page_size_val]; omega
  · have hO : o.val = a.val % 4096 := by rw [o_post, cast_usize, i_post, page_size_val]
    have hn' : n.val + a.val % 4096 ≤ 4096 := by
      have : i2.val = 4096 - a.val % 4096 := by
        rw [i2_post, i1_post, cast_usize, page_size_val, hO]
      have hle : n.val ≤ i2.val := by have := ‹n ≤ i2›; scalar_tac
      omega
    have ha := u32_lt a
    step with page_spec m a hinv as ⟨r, hr⟩
    rcases r with _ | pg
    · simp only [WP.spec_ok]
      rw [decodeLE_readN_zero]
      · rfl
      · intro j hj
        rw [read_nat _ _ (by omega), show (a.val + j) / 4096 = a.val / 4096 by omega, ← hr]
        rfl
    · simp only
      have hpi := pageAt_inv hinv hr.symm
      step with load_loop0_spec m a o 0#u64 n pg hn (by simp) (by omega)
        (fun j hj => by
          rw [read_nat _ _ (by omega), show (a.val + j) / 4096 = a.val / 4096 by omega, ← hr,
            Option.bind_some, cellOf_getD pg hpi _ (by omega)]
          congr 2; omega) as ⟨r, hr'⟩
      simpa using hr'
  · step with load_loop1_spec m a 0#u64 n hinv hn (by simp) as ⟨r, hr⟩
    simpa using hr

/-! ## Stores -/

/-- `m` with page slot `i4` of directory `i3` (directory `d`) holding `pg`. -/
def withPage (m : memory.Memory) (i3 i4 : Usize) (d : memory.Dir) (pg : memory.Page) : memory.Memory :=
  { perm_dirs := m.perm_dirs, dirs := m.dirs.set i3 (.Full { pages := d.pages.set i4 (.Full pg) }) }

theorem vec_set_self {α : Type} (v : alloc.vec.Vec α) (i : Usize) (x : α) (h : i.val < v.val.length)
    (hx : v.val[i.val] = x) : v.set i x = v := by
  apply alloc.vec.Vec.ext
  rw [alloc.vec.Vec.set_val_eq, ← hx, List.set_getElem_self]

theorem pageAt_withPage (m : memory.Memory) (hinv : MemInv m) (a : U32) (i3 i4 : Usize) (d : memory.Dir)
    (pg : memory.Page) (h3 : i3.val = a.val / 4096 / 1024) (h4 : i4.val = a.val / 4096 % 1024)
    (hd : d.pages.val.length = 1024) :
    pageAt (withPage m i3 i4 d pg) (a.val / 4096) = some pg := by
  have hl := hinv.2.1
  simp only [alloc.vec.Vec.length] at hl
  have hD := u32_div_lt a
  rw [pageAt_eq]
  have hDl : a.val / 4096 / 1024 < m.dirs.val.length := by omega
  simp only [withPage, alloc.vec.Vec.set_val_eq, List.getElem?_set, h3, h4, hDl, hd, if_true]
  unfold slotPage
  simp only [show a.val / 4096 % 1024 < 1024 by omega, if_true]

/-- The fast store loop, writing octets `k, …, n − 1` into page `pg` at offsets `o + k, …`: the
    memory with the resulting page is jam-lean's `writeN` of those octets. -/
theorem store_loop2_spec (m : memory.Memory) (hinv : MemInv m) (a : U32) (i3 i4 : Usize) (d : memory.Dir)
    (h3 : i3.val = a.val / 4096 / 1024) (h4 : i4.val = a.val / 4096 % 1024)
    (hd : d.pages.val.length = 1024)
    (n o k : Usize) (x : U64) (pg : memory.Page) (ho : o.val = a.val % 4096) (hk : k.val ≤ n.val)
    (hon : o.val + n.val ≤ 4096) (hinvk : MemInv (withPage m i3 i4 d pg)) :
    memory.Memory.store_loop2 n o k x pg ⦃ pg' => MemInv (withPage m i3 i4 d pg') ∧
      memoryOf (withPage m i3 i4 d pg') =
        (memoryOf (withPage m i3 i4 d pg)).writeN (a.val + k.val) (PVM.Num.encodeLE (n.val - k.val) x.val) ⦄ := by
  unfold memory.Memory.store_loop2
  split
  · step as ⟨xm, hxm⟩
    step as ⟨ok', hok'⟩
    step as ⟨b, hb⟩
    step as ⟨dat, hdat⟩
    step as ⟨mrk, hmrk⟩
    step as ⟨x1, hx1⟩
    step as ⟨k1, hk1⟩
    have hkn : k.val < n.val := by scalar_tac
    have hA : a.val + k.val < 2 ^ 32 := by have := u32_lt a; omega
    have hP : (a.val + k.val) / 4096 = a.val / 4096 := by omega
    have hO : (a.val + k.val) % 4096 = ok'.val := by rw [hok', ho]; omega
    have hpgA := pageAt_withPage m hinv a i3 i4 d pg h3 h4 hd
    have hpi := pageAt_inv hinvk hpgA
    obtain ⟨hc, hp⟩ := page_set pg { data := dat, mark := mrk } ok'.val b (by omega) hpi.1
      (by rw [hdat, Aeneas.Std.Array.set_val_eq]) (by rw [hmrk, Aeneas.Std.Array.set_val_eq])
    have hl := hinv.2.1
    simp only [alloc.vec.Vec.length] at hl
    have hD := u32_div_lt a
    have hDl : a.val / 4096 / 1024 < m.dirs.val.length := by omega
    have hcore := write_core (withPage m i3 i4 d pg) (withPage m i3 i4 d { data := dat, mark := mrk })
      hinvk (a.val + k.val) hA (byte b) { pages := d.pages.set i4 (.Full { data := dat, mark := mrk }) } _ rfl
      (by simp only [withPage, alloc.vec.Vec.set_val_eq, List.set_set, hP, h3])
      (by
        simp only [alloc.vec.Vec.set_val_eq]
        unfold basePages
        simp only [withPage, alloc.vec.Vec.set_val_eq, List.getElem?_set, hP, h3, hDl, if_true,
          List.set_set, h4])
      hp
      (by intro o' _; rw [hc, hO, hP, hpgA]; rfl)
    have hw := write_bridge (withPage m i3 i4 d pg) (withPage m i3 i4 d { data := dat, mark := mrk })
      (a.val + k.val) hA (byte b) rfl hcore.2
    step with store_loop2_spec m hinv a i3 i4 d h3 h4 hd n o k1 x1 { data := dat, mark := mrk } ho
      (by scalar_tac) hon hcore.1 as ⟨r, hr1, hr2⟩
    refine ⟨hr1, ?_⟩
    have hbyte : byte b = UInt8.ofNat (x.val % 256) := by
      simp only [byte, hb, UScalar.cast_val_eq, UScalarTy.numBits, hxm]
      simp
    rw [hr2, hw, hbyte, hx1, hk1,
      show n.val - k.val = (n.val - (k.val + 1)) + 1 by omega, Spec.Pvm.encodeLE_succ,
      Spec.Pvm.writeN_cons, Nat.add_assoc]
  · simp only [WP.spec_ok]
    have : n.val - k.val = 0 := by scalar_tac
    simp [this, Spec.Pvm.encodeLE_zero, hinvk]
termination_by n.val - k.val
decreasing_by scalar_decr_tac

/-- A store of the low `n` octets of `v`: $\mu'^\circlearrowleft_{a \dots + n} = \mathcal{E}_n(v)$, exactly,
    on every path (within one allocated page, into its arrays; otherwise octet by octet). Any `n` (past
    8 octets, $\mathcal{E}_n$ pads with zeros, as the Rust does). -/
theorem store_spec (m : memory.Memory) (a : U32) (n : Usize) (v : U64) (hinv : MemInv m) :
    memory.Memory.store m a n v ⦃ m' => MemInv m' ∧
      memoryOf m' = (memoryOf m).writeN a.val (PVM.Num.encodeLE n.val v.val) ⦄ := by
  unfold memory.Memory.store
  have hl := hinv.2.1
  simp only [alloc.vec.Vec.length] at hl
  have hD := u32_div_lt a
  step*
  · simp [page_size_val]
  · rw [o_post, i1_post, cast_usize, cast_usize, i_post, page_size_val]; omega
  · have hO : o.val = a.val % 4096 := by rw [o_post, cast_usize, i_post, page_size_val]
    have hn' : o.val + n.val ≤ 4096 := by
      have : i2.val = 4096 - a.val % 4096 := by
        rw [i2_post, i1_post, cast_usize, page_size_val, hO]
      have hle : n.val ≤ i2.val := by have := ‹n ≤ i2›; scalar_tac
      omega
    step with dir_of_spec a as ⟨i3, h3⟩
    step as ⟨o1, imb, ho1, himb⟩
    have hDl : i3.val < m.dirs.val.length := by omega
    have hent : m.dirs.val[a.val / 4096 / 1024]? = some o1 := by
      rw [← h3, List.getElem?_eq_getElem hDl, ho1]
    rcases o1 with _ | d
    · -- no directory: the octet-by-octet loop, on `m` itself
      simp only
      rw [himb, vec_set_self m.dirs i3 .Empty hDl ho1.symm]
      step with store_loop0_spec m a n 0#usize v hinv (by simp) as ⟨r, hr, hw⟩
      exact ⟨hr, by simpa using hw⟩
    · have hdi := hinv.2.2 _ d hent
      have hd := hdi.1
      simp only [alloc.vec.Vec.length] at hd
      simp only
      step with page_in_dir_spec a as ⟨i4, h4⟩
      step as ⟨o2, imb1, ho2, himb1⟩
      rcases o2 with _ | pg
      · -- no page: the octet-by-octet loop, on `m` itself
        simp only
        rw [himb, himb1, vec_set_self d.pages i4 .Empty (by omega) ho2.symm,
          vec_set_self m.dirs i3 (.Full { pages := d.pages }) hDl (by rw [← ho1])]
        step with store_loop1_spec m a n 0#usize v hinv (by simp) as ⟨r, hr, hw⟩
        exact ⟨hr, by simpa using hw⟩
      · -- an allocated page: the in-page loop
        simp only
        have hm0 : withPage m i3 i4 d pg = m := by
          unfold withPage
          rw [vec_set_self d.pages i4 (.Full pg) (by omega) ho2.symm]
          rw [vec_set_self m.dirs i3 (.Full { pages := d.pages }) hDl (by rw [← ho1])]
        step with store_loop2_spec m hinv a i3 i4 d h3 h4 hd n o 0#usize v pg hO (by simp) hn'
          (by rw [hm0]; exact hinv) as ⟨pg1, hr1, hr2⟩
        rw [hm0] at hr2
        rw [himb, himb1]
        exact ⟨hr1, by simpa [withPage] using hr2⟩
  · step with store_loop3_spec m a n 0#usize v hinv (by simp) as ⟨r, hr, hw⟩
    exact ⟨hr, by simpa using hw⟩

end Refines.JamPvm
