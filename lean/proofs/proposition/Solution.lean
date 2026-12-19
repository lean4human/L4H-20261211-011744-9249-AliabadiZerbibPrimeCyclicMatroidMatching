import Target

open Matroid Set

/-! A rank-two counterexample to Aliabadi–Zerbib, Question 2.8, with `p = 5` and `n = 2`.

* `M` has ground set `0, 1, 2, 3`, the progression `0 + j * 1` for `j < 4`.
  Its elements `0, 1, 2` are parallel and `3` is a coloop, so its bases are `{x, 3}`.
* `N` has ground set `1, 2, 3, 4`, so zero is excluded. Its parallel classes are `{1, 2}`
  and `{3, 4}`, so its bases are the pairs meeting both classes.
  It is loopless, has rank two and has no coloop, so it is sparse paving.
* Both ground sets have four elements, which is the second alternative of the question.
* For the ordered basis `(2, 3)` of `M`, the conditions `2 + b₁ ∉ E(M)` and `3 + b₂ ∉ E(M)`
  force `b₁ = 2` and `b₂ = 1`. These lie in one parallel class of `N`, so `(b₁, b₂)` is not
  an ordered basis of `N`.

Both matroids are pulled back from the free matroid on the two labels `0` and `1`. -/

/-- The progression 0, 1, 2, 3 in `ZMod 5`. -/
def AZ.groundM : Set (ZMod 5) := ↑({0, 1, 2, 3} : Finset (ZMod 5))

/-- The nonzero residues modulo five. -/
def AZ.groundN : Set (ZMod 5) := ↑({1, 2, 3, 4} : Finset (ZMod 5))

/-- Label 1 marks the coloop 3; every other element gets label 0. -/
def AZ.labelM (x : ZMod 5) : ZMod 5 := if x = 3 then 1 else 0

/-- Label 0 marks the class 1, 2; label 1 marks the class 3, 4. -/
def AZ.labelN (x : ZMod 5) : ZMod 5 := if x = 1 ∨ x = 2 then 0 else 1

/-- The labels. -/
def AZ.labels : Set (ZMod 5) := {0, 1}

/-- The source matroid. -/
noncomputable def AZ.M : Matroid (ZMod 5) := (freeOn AZ.labels).comapOn AZ.groundM AZ.labelM

/-- The target matroid. -/
noncomputable def AZ.N : Matroid (ZMod 5) := (freeOn AZ.labels).comapOn AZ.groundN AZ.labelN

theorem AZ.labelM_mem (x : ZMod 5) : AZ.labelM x ∈ AZ.labels := by
  unfold AZ.labelM AZ.labels
  split_ifs <;> simp

theorem AZ.labelN_mem (x : ZMod 5) : AZ.labelN x ∈ AZ.labels := by
  unfold AZ.labelN AZ.labels
  split_ifs <;> simp

theorem AZ.M_indep_iff (I : Set (ZMod 5)) :
    AZ.M.Indep I ↔ InjOn AZ.labelM I ∧ I ⊆ AZ.groundM := by
  rw [AZ.M, comapOn_indep_iff, freeOn_indep_iff]
  exact and_iff_right (image_subset_iff.2 fun x _ => AZ.labelM_mem x)

theorem AZ.N_indep_iff (I : Set (ZMod 5)) :
    AZ.N.Indep I ↔ InjOn AZ.labelN I ∧ I ⊆ AZ.groundN := by
  rw [AZ.N, comapOn_indep_iff, freeOn_indep_iff]
  exact and_iff_right (image_subset_iff.2 fun x _ => AZ.labelN_mem x)

theorem AZ.M_isBase_iff (B : Set (ZMod 5)) :
    AZ.M.IsBase B ↔ AZ.labelM '' B = AZ.labels ∧ InjOn AZ.labelM B ∧ B ⊆ AZ.groundM := by
  have hs : SurjOn AZ.labelM AZ.groundM (freeOn AZ.labels).E := by
    intro y hy
    simp only [freeOn_ground, AZ.labels, mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact ⟨0, by simp [AZ.groundM], by decide⟩
    · exact ⟨3, by simp [AZ.groundM], by decide⟩
  rw [AZ.M, comapOn_isBase_iff_of_surjOn hs, freeOn_isBase_iff]

theorem AZ.N_isBase_iff (B : Set (ZMod 5)) :
    AZ.N.IsBase B ↔ AZ.labelN '' B = AZ.labels ∧ InjOn AZ.labelN B ∧ B ⊆ AZ.groundN := by
  have hs : SurjOn AZ.labelN AZ.groundN (freeOn AZ.labels).E := by
    intro y hy
    simp only [freeOn_ground, AZ.labels, mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact ⟨1, by simp [AZ.groundN], by decide⟩
    · exact ⟨3, by simp [AZ.groundN], by decide⟩
  rw [AZ.N, comapOn_isBase_iff_of_surjOn hs, freeOn_isBase_iff]

/-- Injectivity on a pair with distinct labels. -/
theorem AZ.injOn_pair (f : ZMod 5 → ZMod 5) (u v : ZMod 5) (h : f u ≠ f v) :
    InjOn f {u, v} := by
  intro x hx y hy hxy
  simp only [mem_insert_iff, mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rfl
  · exact absurd hxy h
  · exact absurd hxy.symm h
  · rfl

theorem AZ.M_base_23 : AZ.M.IsBase {2, 3} := by
  rw [AZ.M_isBase_iff]
  refine ⟨?_, AZ.injOn_pair _ _ _ (by decide), ?_⟩
  · rw [image_pair]
    show ({AZ.labelM 2, AZ.labelM 3} : Set (ZMod 5)) = {0, 1}
    have h2 : AZ.labelM 2 = 0 := by decide
    have h3 : AZ.labelM 3 = 1 := by decide
    rw [h2, h3]
  · intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp [AZ.groundM]

theorem AZ.N_base_13 : AZ.N.IsBase {1, 3} := by
  rw [AZ.N_isBase_iff]
  refine ⟨?_, AZ.injOn_pair _ _ _ (by decide), ?_⟩
  · rw [image_pair]
    show ({AZ.labelN 1, AZ.labelN 3} : Set (ZMod 5)) = {0, 1}
    have h1 : AZ.labelN 1 = 0 := by decide
    have h3 : AZ.labelN 3 = 1 := by decide
    rw [h1, h3]
  · intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp [AZ.groundN]

theorem AZ.N_base_24 : AZ.N.IsBase {2, 4} := by
  rw [AZ.N_isBase_iff]
  refine ⟨?_, AZ.injOn_pair _ _ _ (by decide), ?_⟩
  · rw [image_pair]
    show ({AZ.labelN 2, AZ.labelN 4} : Set (ZMod 5)) = {0, 1}
    have h2 : AZ.labelN 2 = 0 := by decide
    have h4 : AZ.labelN 4 = 1 := by decide
    rw [h2, h4]
  · intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp [AZ.groundN]

theorem AZ.M_eRank : AZ.M.eRank = 2 := by
  rw [← AZ.M_base_23.encard_eq_eRank]
  exact encard_pair (by decide)

theorem AZ.N_eRank : AZ.N.eRank = 2 := by
  rw [← AZ.N_base_13.encard_eq_eRank]
  exact encard_pair (by decide)

theorem AZ.N_dual_base_24 : AZ.N✶.IsBase {2, 4} := by
  have hsub : ({2, 4} : Set (ZMod 5)) ⊆ AZ.N.E := by
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    show x ∈ AZ.groundN
    rcases hx with rfl | rfl <;> simp [AZ.groundN]
  rw [dual_isBase_iff hsub]
  have hdiff : AZ.N.E \ {2, 4} = {1, 3} := by
    show AZ.groundN \ {2, 4} = {1, 3}
    ext x
    simp only [AZ.groundN, Finset.coe_insert, Finset.coe_singleton, mem_sdiff, mem_insert_iff,
      mem_singleton_iff]
    revert x
    decide
  rw [hdiff]
  exact AZ.N_base_13

theorem AZ.N_dual_eRank : AZ.N✶.eRank = 2 := by
  rw [← AZ.N_dual_base_24.encard_eq_eRank]
  exact encard_pair (by decide)

/-- A finite subset whose extended cardinality plus one is two is a singleton. -/
theorem AZ.singleton_of_encard (X : Set (ZMod 5)) (h : X.encard + 1 = 2) : ∃ x, X = {x} := by
  have hfin : X.Finite := Set.toFinite X
  rw [← hfin.cast_ncard_eq] at h
  have h1 : X.ncard = 1 := by
    have h' : ((X.ncard + 1 : ℕ) : ℕ∞) = ((2 : ℕ) : ℕ∞) := by
      push_cast
      exact h
    have h'' : X.ncard + 1 = 2 := by exact_mod_cast h'
    omega
  exact ncard_eq_one.1 h1

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hp : Nat.Prime 5 := by norm_num
  have key := h 5 hp 2 AZ.M AZ.N (by norm_num)
    ⟨Set.toFinite _⟩ ⟨Set.toFinite _⟩
    (loopless_iff_forall_isNonloop.2 fun e he =>
      indep_singleton.1 ((AZ.M_indep_iff _).2 ⟨injOn_singleton _ _, singleton_subset_iff.2 he⟩))
    (loopless_iff_forall_isNonloop.2 fun e he =>
      indep_singleton.1 ((AZ.N_indep_iff _).2 ⟨injOn_singleton _ _, singleton_subset_iff.2 he⟩))
    (by rw [AZ.M_eRank]; rfl) (by rw [AZ.N_eRank]; rfl)
  have hpav : (∀ X ⊆ AZ.N.E, X.encard + 1 = AZ.N.eRank → AZ.N.Indep X) ∧
      (∀ X ⊆ AZ.N✶.E, X.encard + 1 = AZ.N✶.eRank → AZ.N✶.Indep X) := by
    refine ⟨?_, ?_⟩
    · intro X hX hc
      rw [AZ.N_eRank] at hc
      obtain ⟨x, rfl⟩ := AZ.singleton_of_encard X hc
      exact (AZ.N_indep_iff _).2 ⟨injOn_singleton _ _, hX⟩
    · intro X hX hc
      rw [AZ.N_dual_eRank] at hc
      obtain ⟨x, rfl⟩ := AZ.singleton_of_encard X hc
      rw [dual_indep_iff_exists']
      refine ⟨hX, ?_⟩
      by_cases h13 : x = 1 ∨ x = 3
      · refine ⟨{2, 4}, AZ.N_base_24, ?_⟩
        rw [disjoint_singleton_left]
        rcases h13 with rfl | rfl <;> simp only [mem_insert_iff, mem_singleton_iff] <;> decide
      · refine ⟨{1, 3}, AZ.N_base_13, ?_⟩
        rw [disjoint_singleton_left]
        simp only [mem_insert_iff, mem_singleton_iff]
        exact h13
  have hcard : AZ.M.E.ncard = AZ.N.E.ncard := by
    show AZ.groundM.ncard = AZ.groundN.ncard
    rw [AZ.groundM, AZ.groundN, ncard_coe_finset, ncard_coe_finset]
    rfl
  have hprog : ∃ (a d : ZMod 5) (k : ℕ), 0 < k ∧
      AZ.M.E = Set.range (fun i : Fin k => a + i.val • d) := by
    refine ⟨0, 1, 4, by norm_num, ?_⟩
    show AZ.groundM = _
    ext x
    simp only [AZ.groundM, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff, mem_range]
    revert x
    decide
  have hzero : (0 : ZMod 5) ∉ AZ.N.E := by
    show (0 : ZMod 5) ∉ AZ.groundN
    rw [AZ.groundN, Finset.mem_coe]
    decide
  have hinj : Function.Injective ![(2 : ZMod 5), 3] := by decide
  have hrange : Set.range ![(2 : ZMod 5), 3] = {2, 3} := by
    ext x
    simp only [mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h.symm
  have hbaseM : AZ.M.IsBase (Set.range ![(2 : ZMod 5), 3]) := by
    rw [hrange]
    exact AZ.M_base_23
  obtain ⟨b, -, hbase, hsum⟩ :=
    key hpav (Or.inr ⟨hcard, Or.inl hprog⟩) hzero ![(2 : ZMod 5), 3] hinj hbaseM
  obtain ⟨-, hinjOn, hsub⟩ := (AZ.N_isBase_iff _).1 hbase
  have hb0 : b 0 ∈ AZ.groundN := hsub (mem_range_self 0)
  have hb1 : b 1 ∈ AZ.groundN := hsub (mem_range_self 1)
  have hs0 : (2 : ZMod 5) + b 0 ∉ AZ.groundM := hsum 0
  have hs1 : (3 : ZMod 5) + b 1 ∉ AZ.groundM := hsum 1
  rw [AZ.groundN, Finset.mem_coe] at hb0 hb1
  rw [AZ.groundM, Finset.mem_coe] at hs0 hs1
  have f0 : ∀ y : ZMod 5, y ∈ ({1, 2, 3, 4} : Finset (ZMod 5)) →
      (2 + y) ∉ ({0, 1, 2, 3} : Finset (ZMod 5)) → y = 2 := by decide
  have f1 : ∀ y : ZMod 5, y ∈ ({1, 2, 3, 4} : Finset (ZMod 5)) →
      (3 + y) ∉ ({0, 1, 2, 3} : Finset (ZMod 5)) → y = 1 := by decide
  have e0 := f0 (b 0) hb0 hs0
  have e1 := f1 (b 1) hb1 hs1
  have hlab : AZ.labelN (b 0) = AZ.labelN (b 1) := by
    rw [e0, e1]
    decide
  have heq := hinjOn (mem_range_self 0) (mem_range_self 1) hlab
  rw [e0, e1] at heq
  exact absurd heq (by decide)
