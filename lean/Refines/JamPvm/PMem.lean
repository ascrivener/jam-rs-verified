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

/-! ## Writes -/

/-- If `m'` has `m`'s page modes and `m`'s entries except `b` at `a`, it is jam-lean's write. -/
theorem write_bridge (m m' : pmem.PMem) (a : U32) (b : UInt8) (hp : m'.perms = m.perms)
    (hc : ∀ i, i < 2 ^ 32 → cell m' i = if i = a.val then some b else cell m i) :
    pmemOf m' = (pmemOf m).write a.val b := by
  rw [Spec.Pvm.write_eq, u32_mod]
  have ep : (pmemOf m').pages = (pmemOf m).pages := by
    simp only [pmemOf, pagesList, permAt, hp]
  have eb : (pmemOf m').bytes = (pmemOf m).bytes.insert a.val b := by
    apply Std.ExtTreeMap.ext_getElem?; intro i
    rw [bytes_getElem?, Std.ExtTreeMap.getElem?_insert, bytes_getElem?]
    by_cases hi : i < 2 ^ 32
    · rw [if_pos hi, if_pos hi, hc i hi]
      by_cases h : i = a.val
      · subst h; simp
      · rw [if_neg h, if_neg (by rw [Nat.compare_eq_eq]; exact Ne.symm h)]
    · rw [if_neg hi, if_neg hi, if_neg]
      rw [Nat.compare_eq_eq]; have := u32_lt a; omega
  cases h1 : pmemOf m'
  cases h2 : pmemOf m
  rw [h1, h2] at eb ep
  simp only at eb ep
  rw [eb, ep]

/-- A page update at page `P`, offset `O`: every entry as before except `b` at `4096 P + O`. -/
theorem cell_update (m m' : pmem.PMem) (P O : Nat) (pg' : pmem.Page) (b : UInt8) (hO : O < 4096)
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
def slotPage (s : Option (Option pmem.Page)) : Option pmem.Page :=
  match s with
  | some (some pg) => some pg
  | _ => none

theorem pageAt_eq (m : pmem.PMem) (p : Nat) :
    pageAt m p = match m.dirs.val[p / 1024]? with
      | some (some dir) => slotPage dir.pages.val[p % 1024]?
      | _ => none := by
  unfold pageAt slotPage
  rcases m.dirs.val[p / 1024]? with _ | _ | dir
  · rfl
  · rfl
  · rcases dir.pages.val[p % 1024]? with _ | _ | pg <;> rfl

/-- The pages of directory `D` before a write: its slots if allocated, else all empty. -/
def basePages (m : pmem.PMem) (D : Nat) : List (Option pmem.Page) :=
  match m.dirs.val[D]? with
  | some (some dir) => dir.pages.val
  | _ => List.replicate 1024 none

theorem slotPage_replicate (n j : Nat) :
    slotPage (List.replicate n (none : Option pmem.Page))[j]? = none := by
  rw [List.getElem?_replicate]; split <;> rfl

theorem basePages_slot (m : pmem.PMem) (D j : Nat) (hj : j < 1024) :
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
theorem write_core (m m' : pmem.PMem) (hinv : PMemInv m) (a : U32) (b : UInt8) (dir' : pmem.Dir)
    (pg' : pmem.Page) (hperms : m'.perms = m.perms)
    (hdirs : m'.dirs.val = m.dirs.val.set (a.val / 4096 / 1024) (some dir'))
    (hpages : dir'.pages.val = (basePages m (a.val / 4096 / 1024)).set (a.val / 4096 % 1024) (some pg'))
    (hpg : PageInv pg')
    (hcell : ∀ o, o < 4096 → cellOf pg' o =
      if o = a.val % 4096 then some b else (pageAt m (a.val / 4096)).bind (cellOf · o)) :
    PMemInv m' ∧ ∀ i, i < 2 ^ 32 → cell m' i = if i = a.val then some b else cell m i := by
  have hD : a.val / 4096 / 1024 < 1024 := u32_div_lt a
  have hJ : a.val / 4096 % 1024 < 1024 := Nat.mod_lt _ (by norm_num)
  obtain ⟨hl1, hl2, hdi⟩ := hinv
  simp only [alloc.vec.Vec.length] at hl1 hl2
  have hDl : a.val / 4096 / 1024 < m.dirs.val.length := by omega
  -- the old directory's slots
  have hbase_len : (basePages m (a.val / 4096 / 1024)).length = 1024 := by
    unfold basePages
    rcases h : m.dirs.val[a.val / 4096 / 1024]? with _ | _ | dir
    · simp only [List.length_replicate]
    · simp only [List.length_replicate]
    · have := (hdi _ dir h).1; simpa only [alloc.vec.Vec.length] using this
  have hbase_inv : ∀ (j : Nat) pg0, (basePages m (a.val / 4096 / 1024))[j]? = some (some pg0) → PageInv pg0 := by
    intro j pg0 hj
    unfold basePages at hj
    rcases h : m.dirs.val[a.val / 4096 / 1024]? with _ | _ | dir <;> simp only [h] at hj
    · rw [List.getElem?_replicate] at hj; split at hj <;> cases hj
    · rw [List.getElem?_replicate] at hj; split at hj <;> cases hj
    · exact (hdi _ dir h).2.1 j pg0 hj
  have hdir' : DirInv dir' := by
    refine ⟨?_, ?_, ⟨a.val / 4096 % 1024, pg', ?_⟩⟩
    · simp only [alloc.vec.Vec.length, hpages, List.length_set, hbase_len]
    · intro j pg0 hj
      rw [hpages, List.getElem?_set] at hj
      split at hj
      · rename_i hjJ
        rw [if_pos (by rw [hbase_len]; omega)] at hj
        cases hj; exact hpg
      · exact hbase_inv j pg0 hj
    · rw [hpages, List.getElem?_set, if_pos rfl, if_pos (by rw [hbase_len]; exact hJ)]
  refine ⟨⟨by rw [hperms]; simpa [alloc.vec.Vec.length] using hl1,
    by simp only [alloc.vec.Vec.length, hdirs, List.length_set]; exact hl2, ?_⟩, ?_⟩
  · intro d dir0 hd
    rw [hdirs, List.getElem?_set] at hd
    split at hd
    · simp only [hDl, if_true, Option.some.injEq] at hd; subst hd; exact hdir'
    · exact hdi d dir0 hd
  · intro i _
    have hP : a.val / 4096 = 1024 * (a.val / 4096 / 1024) + a.val / 4096 % 1024 := by omega
    have := cell_update m m' (a.val / 4096) (a.val % 4096) pg' b (Nat.mod_lt _ (by norm_num))
      (fun p hp => by
        rw [pageAt_eq m' p, hdirs, List.getElem?_set]
        by_cases hpD : a.val / 4096 / 1024 = p / 1024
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
    rw [this, show 4096 * (a.val / 4096) + a.val % 4096 = a.val by omega]

/-- Writing `v` at offset `O` of a page: the entry at `O` becomes `v`, the others stay, and unmarked
    octets stay 0. -/
theorem page_set (pg pg' : pmem.Page) (O : Nat) (v : U8) (hO : O < 4096)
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
def blankPage : pmem.Page := { data := Array.repeat 4096#usize 0#u8, mark := Array.repeat 4096#usize false }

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
    pmem.new_page o v ⦃ pg => pg.data.val = blankPage.data.val.set o.val v ∧
      pg.mark.val = blankPage.mark.val.set o.val true ⦄ := by
  unfold pmem.new_page
  step*
  rw [a2_post, a3_post, Aeneas.Std.Array.set_val_eq, Aeneas.Std.Array.set_val_eq]
  exact ⟨rfl, rfl⟩

theorem new_dir_loop_spec (pages : alloc.vec.Vec (Option pmem.Page)) (k : U32)
    (hk : k.val ≤ 1024) (hl : pages.length + (1024 - k.val) ≤ 1024) :
    pmem.new_dir_loop pages k ⦃ r => r.val = pages.val ++ List.replicate (1024 - k.val) none ⦄ := by
  unfold pmem.new_dir_loop
  split
  · rename_i hlt
    have hlt' : k.val < 1024 := by simpa [dir_pages_val] using hlt
    step with alloc.vec.Vec.push_spec pages none (by scalar_tac) as ⟨d1, hd1⟩
    step as ⟨k1, hk1⟩
    step with new_dir_loop_spec d1 k1 (by scalar_tac) (by simp_all; omega) as ⟨r, hr⟩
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

theorem new_dir_spec : pmem.new_dir ⦃ d => d.pages.val = List.replicate 1024 none ⦄ := by
  unfold pmem.new_dir
  step as ⟨i, hi⟩
  step with new_dir_loop_spec (alloc.vec.Vec.with_capacity (Option pmem.Page) i) 0#u32 (by simp)
    (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]) as ⟨r, hr⟩
  rw [hr]; rfl

attribute [local step] new_dir_spec new_page_spec dir_of_spec page_in_dir_spec

/-- $\mu'^\circlearrowleft_a = v$, exactly (an explicit entry, as jam-lean's `write`). -/
theorem write_spec (m : pmem.PMem) (a : U32) (v : U8) (hinv : PMemInv m) :
    pmem.PMem.write m a v ⦃ m' => PMemInv m' ∧ pmemOf m' = (pmemOf m).write a.val (byte v) ⦄ := by
  unfold pmem.PMem.write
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
          rw [List.getElem?_eq_getElem (by omega), ← o1_post, ‹o1 = some d›])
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
    have hent : m.dirs.val[a.val / 4096 / 1024]? = some none := by
      rw [hDi, List.getElem?_eq_getElem (by omega), ← o1_post, ‹o1 = none›]
    obtain ⟨hc, hp⟩ := page_set blankPage p o.val v (by omega) blank_zero p_post p_post1
    have hcore := write_core m { perms := m.perms, dirs := index_mut_back2 (some { pages := index_mut_back1 (some p) }) } hinv a (byte v) { pages := index_mut_back1 (some p) } p rfl
      (by rw [index_mut_back2_post, index_mut_back_post]
          simp only [alloc.vec.Vec.set_val_eq, List.set_set, hDi])
      (by rw [index_mut_back1_post]
          simp only [alloc.vec.Vec.set_val_eq, d_post, hJi]
          unfold basePages; rw [hent])
      hp
      (by intro o' _; rw [hc, hO, cellOf_blank, pageAt_eq, hent]; rfl)
    exact ⟨hcore.1, write_bridge m _ a (byte v) rfl hcore.2⟩
  · -- a new page in an existing directory
    have hent : m.dirs.val[a.val / 4096 / 1024]? = some (some d) := by
      rw [hDi, List.getElem?_eq_getElem (by omega), ← o1_post, ‹o1 = some d›]
    have hdl := (hinv.2.2 _ d hent).1
    simp only [alloc.vec.Vec.length] at hdl
    have hsl : d.pages.val[a.val / 4096 % 1024]? = some none := by
      rw [hJi, List.getElem?_eq_getElem (by omega), ← o2_post, ‹o2 = none›]
    obtain ⟨hc, hp⟩ := page_set blankPage p o.val v (by omega) blank_zero p_post p_post1
    have hcore := write_core m { perms := m.perms, dirs := index_mut_back (some { pages := index_mut_back2 (some p) }) } hinv a (byte v) { pages := index_mut_back2 (some p) } p rfl
      (by rw [index_mut_back_post]
          simp only [alloc.vec.Vec.set_val_eq, hDi])
      (by rw [index_mut_back2_post, index_mut_back1_post]
          simp only [alloc.vec.Vec.set_val_eq, List.set_set, hJi]
          unfold basePages; rw [hent])
      hp
      (by intro o' _; rw [hc, hO, cellOf_blank, pageAt_eq, hent]; simp only; unfold slotPage; rw [hsl]; rfl)
    exact ⟨hcore.1, write_bridge m _ a (byte v) rfl hcore.2⟩
  · -- an existing page
    have hent : m.dirs.val[a.val / 4096 / 1024]? = some (some d) := by
      rw [hDi, List.getElem?_eq_getElem (by omega), ← o1_post, ‹o1 = some d›]
    have hdl := (hinv.2.2 _ d hent).1
    simp only [alloc.vec.Vec.length] at hdl
    have hsl : d.pages.val[a.val / 4096 % 1024]? = some (some pg) := by
      rw [hJi, List.getElem?_eq_getElem (by omega), ← o2_post, ‹o2 = some pg›]
    have hpgA : pageAt m (a.val / 4096) = some pg := by
      rw [pageAt_eq, hent]; simp only; unfold slotPage; rw [hsl]
    obtain ⟨hc, hp⟩ := page_set pg { data := a1, mark := a2 } o.val v (by omega)
      (pageAt_inv hinv hpgA).1 (by rw [a1_post, Aeneas.Std.Array.set_val_eq])
      (by rw [a2_post, Aeneas.Std.Array.set_val_eq])
    have hcore := write_core m { perms := m.perms, dirs := index_mut_back (some { pages := index_mut_back1 (some { data := a1, mark := a2 }) }) } hinv a (byte v)
      { pages := index_mut_back1 (some { data := a1, mark := a2 }) } _ rfl
      (by rw [index_mut_back_post]
          simp only [alloc.vec.Vec.set_val_eq, hDi])
      (by rw [index_mut_back1_post]
          simp only [alloc.vec.Vec.set_val_eq, hJi]
          unfold basePages; rw [hent])
      hp
      (by intro o' _; rw [hc, hO, hpgA]; rfl)
    exact ⟨hcore.1, write_bridge m _ a (byte v) rfl hcore.2⟩

end Refines.JamPvmPMem
