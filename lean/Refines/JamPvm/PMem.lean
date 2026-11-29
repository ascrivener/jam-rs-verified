import Bridge.JamPvm.PMem
import Spec.JamPvm.Memory
import Spec.JamPvm.PMem
open Aeneas Aeneas.Std Result
namespace Refines.JamPvmPMem
open jam_pvm Bridge.Pvm

theorem page_size_val : pmem.PAGE_SIZE.val = 4096 := by simp [pmem.PAGE_SIZE]
theorem dir_pages_val : pmem.DIR_PAGES.val = 1024 := by simp [pmem.DIR_PAGES]

theorem dir_of_spec (a : U32) : pmem.dir_of a ⦃ d => d.val = a.val / 4096 / 1024 ⦄ := by
  unfold pmem.dir_of
  step*
  all_goals (simp only [page_size_val, dir_pages_val] at *; try scalar_tac)
  all_goals (simp only [UScalar.cast_val_eq, UScalarTy.numBits]; rw [Nat.mod_eq_of_lt (by scalar_tac)]; simp_all; omega)

theorem page_in_dir_spec (a : U32) : pmem.page_in_dir a ⦃ j => j.val = a.val / 4096 % 1024 ⦄ := by
  unfold pmem.page_in_dir
  step*
  all_goals simp_all [page_size_val, dir_pages_val]

theorem u32_div_lt (a : U32) : a.val / 4096 / 1024 < 1024 := by
  have : a.val < 2 ^ 32 := by scalar_tac
  omega

theorem page_spec (m : pmem.PMem) (a : U32) (hinv : PMemInv m) :
    pmem.PMem.page m a ⦃ r => r = pageAt m (a.val / 4096) ⦄ := by
  unfold pmem.PMem.page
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

theorem pageAt_inv {m : pmem.PMem} (hinv : PMemInv m) {p : Nat} {pg : pmem.Page}
    (h : pageAt m p = some pg) : PageInv pg := by
  unfold pageAt at h
  rcases hd : m.dirs.val[p / 1024]? with _ | _ | dir <;> simp only [hd] at h <;> try cases h
  rcases hj : dir.pages.val[p % 1024]? with _ | _ | pg' <;> simp only [hj] at h <;> try cases h
  all_goals exact (hinv.2.2 _ dir hd).2.1 _ _ hj

theorem cast_usize (x : U32) : (UScalar.cast .Usize x).val = x.val := U32.cast_Usize_val_eq x

theorem u32_mod (a : U32) : a.val % 2 ^ 32 = a.val := Nat.mod_eq_of_lt (by scalar_tac)

theorem u32_lt (a : U32) : a.val < 2 ^ 32 := by scalar_tac

/-- jam-lean's octet at `a`, through the bridge. -/
theorem read_bridge (m : pmem.PMem) (a : U32) :
    (pmemOf m).read a.val = ((pageAt m (a.val / 4096)).bind fun pg => cellOf pg (a.val % 4096)).getD 0 := by
  rw [Spec.Pvm.read_eq, u32_mod, Std.ExtTreeMap.getD_eq_getD_getElem?, bytes_getElem?,
    if_pos (u32_lt a)]
  rfl

/-- $\mu^\circlearrowleft_a$. -/
theorem read_spec (m : pmem.PMem) (a : U32) (hinv : PMemInv m) :
    pmem.PMem.read m a ⦃ v => byte v = (pmemOf m).read a.val ⦄ := by
  unfold pmem.PMem.read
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
theorem perm_bridge (m : pmem.PMem) (a : U32) :
    (pmemOf m).pages[a.val / 4096]? = (m.perms.val[a.val / 4096]?).bind permOf := by
  rw [pages_getElem?, if_pos (page_lt a)]; rfl

theorem perms_lt (m : pmem.PMem) (a : U32) (hinv : PMemInv m) :
    a.val / 4096 < m.perms.val.length := by
  obtain ⟨h1, _, _⟩ := hinv
  simp only [alloc.vec.Vec.length] at h1
  have := page_lt a; omega

theorem perms_index (m : pmem.PMem) (a : U32) (hinv : PMemInv m) :
    m.perms.val[a.val / 4096]? = some (m.perms.val[a.val / 4096]'(perms_lt m a hinv)) :=
  List.getElem?_eq_getElem _

/-- $a \in \mathbb{V}_\mu$. -/
theorem readable_spec (m : pmem.PMem) (a : U32) (hinv : PMemInv m) :
    pmem.PMem.readable m a ⦃ b => b = (pmemOf m).readable a.val ⦄ := by
  unfold pmem.PMem.readable
  step*
  · simp [page_size_val]
  · rw [i1_post, cast_usize, i_post, page_size_val]; exact perms_lt m a hinv
  all_goals
    rw [Spec.Pvm.readable_eq, perm_bridge, perms_index m a hinv]
    have hi : i1.val = a.val / 4096 := by rw [i1_post, cast_usize, i_post, page_size_val]
    simp only [hi] at p_post
    rw [← p_post]
    simp_all [permOf]

/-- $a \in \mathbb{V}^\ast_\mu$. -/
theorem writable_spec (m : pmem.PMem) (a : U32) (hinv : PMemInv m) :
    pmem.PMem.writable m a ⦃ b => b = (pmemOf m).writable a.val ⦄ := by
  unfold pmem.PMem.writable
  step*
  · simp [page_size_val]
  · rw [i1_post, cast_usize, i_post, page_size_val]; exact perms_lt m a hinv
  all_goals
    rw [Spec.Pvm.writable_eq, perm_bridge, perms_index m a hinv]
    have hi : i1.val = a.val / 4096 := by rw [i1_post, cast_usize, i_post, page_size_val]
    simp only [hi] at p_post
    rw [← p_post]
    simp_all [permOf]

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

/-- Setting the mode of the page holding `a`: jam-lean's `setPages` for that one page (inserting, or
    erasing for `Perm::None`). -/
theorem set_page_spec (m : pmem.PMem) (a : U32) (perm : pmem.Perm) (hinv : PMemInv m) :
    pmem.PMem.set_page m a perm ⦃ m' => PMemInv m' ∧
      pmemOf m' = (pmemOf m).setPages (a.val / 4096) 1 (permOf perm) ⦄ := by
  unfold pmem.PMem.set_page
  step*
  · simp [page_size_val]
  · rw [i1_post, cast_usize, i_post, page_size_val]; exact perms_lt m a hinv
  have hi : i1.val = a.val / 4096 := by rw [i1_post, cast_usize, i_post, page_size_val]
  obtain ⟨h1, h2, h3⟩ := hinv
  refine ⟨⟨?_, h2, h3⟩, ?_⟩
  · rw [index_mut_back_post]; simpa using h1
  rw [Spec.Pvm.setPages_one]
  show ({ bytes := _, pages := _ } : PVM.Memory) = { bytes := _, pages := _ }
  congr 1
  apply Std.ExtTreeMap.ext_getElem?
  intro q
  change (pmemOf _).pages[q]? = (setPage (pmemOf m).pages (a.val / 4096) (permOf perm))[q]?
  rw [setPage_getElem?, pages_getElem?, pages_getElem?]
  unfold permAt
  rw [index_mut_back_post, alloc.vec.Vec.set_val_eq, hi, List.getElem?_set]
  by_cases hq : q = a.val / 4096
  · subst hq
    rw [if_pos (page_lt a), if_pos rfl, if_pos rfl, if_pos (by simpa using perms_lt m a ⟨h1, h2, h3⟩)]
    rfl
  · rw [if_neg (Ne.symm hq), if_neg hq]

theorem empty_loop_spec (dirs : alloc.vec.Vec (Option pmem.Dir)) (k : U32)
    (hk : k.val ≤ 1024) (hl : dirs.length + (1024 - k.val) ≤ 1024) :
    pmem.PMem.empty_loop dirs k ⦃ r => r.val = dirs.val ++ List.replicate (1024 - k.val) none ⦄ := by
  unfold pmem.PMem.empty_loop
  split
  · rename_i hlt
    have hlt' : k.val < 1024 := by simpa [dir_pages_val] using hlt
    step with alloc.vec.Vec.push_spec dirs none (by scalar_tac) as ⟨d1, hd1⟩
    step as ⟨k1, hk1⟩
    step with empty_loop_spec d1 k1 (by scalar_tac) (by simp_all; omega) as ⟨r, hr⟩
    rw [hr, hd1, hk1, List.append_assoc]
    congr 1
    rw [show 1024 - k.val = (1024 - (k.val + 1)) + 1 by omega, List.replicate_succ]
    rfl
  · rename_i hge
    have : k.val ≥ 1024 := by simpa [dir_pages_val] using hge
    simp only [WP.spec_ok]
    rw [show 1024 - k.val = 0 by omega]; simp
termination_by 1024 - k.val
decreasing_by scalar_decr_tac

theorem num_pages_spec : pmem.NUM_PAGES ⦃ n => n.val = 2 ^ 20 ⦄ := by
  unfold pmem.NUM_PAGES
  have h32 : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> simp_all
  step*
  rw [n_post, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
  · rfl
  · have : 2 ^ 32 ≤ Usize.size := by
      simp only [Usize.size]
      exact Nat.pow_le_pow_right (by norm_num) (by simp [Usize.numBits])
    norm_num; omega

/-- The empty RAM. -/
theorem empty_spec : pmem.PMem.empty ⦃ m => PMemInv m ∧ pmemOf m = PVM.Memory.empty ⦄ := by
  unfold pmem.PMem.empty
  step with num_pages_spec as ⟨n, hn⟩
  step with alloc.vec.from_elem_global_spec pmem.Perm.Insts.CoreCloneClone pmem.Perm.None n rfl as ⟨perms, hp1, hp2⟩
  step as ⟨i1, hi1⟩
  step with empty_loop_spec (alloc.vec.Vec.with_capacity (Option pmem.Dir) i1) 0#u32 (by simp) (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]) as ⟨dirs, hd⟩
  have hdirs : dirs.val = List.replicate 1024 none := by
    rw [hd]; rfl
  have hnone : ∀ d : Nat, dirs.val[d]? = some (none : Option pmem.Dir) ∨ dirs.val[d]? = none := by
    intro d; rw [hdirs, List.getElem?_replicate]; split
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine ⟨⟨by rw [hp2, hn], by simp only [alloc.vec.Vec.length, hdirs, List.length_replicate], ?_⟩, ?_⟩
  · intro d dir h
    rcases hnone d with e | e <;> rw [e] at h <;> cases h
  · rw [Spec.Pvm.empty_eq]
    have eb : (pmemOf { perms := perms, dirs := dirs }).bytes = ∅ := by
        apply Std.ExtTreeMap.ext_getElem?; intro i
        show (pmemOf _).bytes[i]? = _
        rw [bytes_getElem?, Std.ExtTreeMap.getElem?_empty]
        split
        · unfold cell pageAt
          rcases hnone (i / 4096 / 1024) with e | e <;> simp [e]
        · rfl
    have ep : (pmemOf { perms := perms, dirs := dirs }).pages = ∅ := by
        apply Std.ExtTreeMap.ext_getElem?; intro p
        show (pmemOf _).pages[p]? = _
        rw [pages_getElem?, Std.ExtTreeMap.getElem?_empty]
        split
        · unfold permAt
          rw [hp1, List.getElem?_replicate]
          split <;> simp [permOf]
        · rfl
    cases hm : pmemOf { perms := perms, dirs := dirs }
    rw [hm] at eb ep
    simp only at eb ep
    rw [eb, ep]

end Refines.JamPvmPMem
