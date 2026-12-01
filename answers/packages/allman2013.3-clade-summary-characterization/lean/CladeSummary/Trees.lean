import CladeSummary.Defs

namespace CladeSummary

noncomputable section

theorem ind_or (p q : Prop) (h : ¬ (p ∧ q)) :
    ind (p ∨ q) = ind p + ind q := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> simp_all [ind]

namespace Tree

theorem leaves_nonempty (T : Tree) : T.leaves.Nonempty := by
  induction T with
  | tip x => exact ⟨x, by simp [leaves]⟩
  | fork L R ihL _ =>
      obtain ⟨x, hx⟩ := ihL
      exact ⟨x, Finset.mem_union_left _ hx⟩

theorem leafCount_pos (T : Tree) : 0 < T.leafCount := by
  induction T <;> simp_all [leafCount] <;> omega

theorem leafCount_eq_card (T : Tree) (h : T.Valid) :
    T.leafCount = T.leaves.card := by
  induction T with
  | tip x => simp [leafCount, leaves]
  | fork L R ihL ihR =>
      rcases h with ⟨hL, hR, hd⟩
      simp only [leafCount, leaves, Finset.card_union_of_disjoint hd,
        ihL hL, ihR hR]

theorem clade_subset (T : Tree) (C : Finset ℕ) (h : C ∈ T.clades) :
    C ⊆ T.leaves := by
  induction T with
  | tip x =>
      simp only [clades, List.mem_singleton] at h
      subst C
      exact Finset.Subset.refl _
  | fork L R ihL ihR =>
      simp only [clades, List.mem_cons, List.mem_append] at h
      rcases h with h | h | h
      · subst C; exact Finset.Subset.refl _
      · exact (ihL h).trans Finset.subset_union_left
      · exact (ihR h).trans Finset.subset_union_right

theorem clade_nonempty (T : Tree) (C : Finset ℕ) (h : C ∈ T.clades) :
    C.Nonempty := by
  induction T with
  | tip x =>
      simp only [clades, List.mem_singleton] at h
      subst C
      exact ⟨x, by simp⟩
  | fork L R ihL ihR =>
      simp only [clades, List.mem_cons, List.mem_append] at h
      rcases h with h | h | h
      · subst C; exact (fork L R).leaves_nonempty
      · exact ihL h
      · exact ihR h

theorem root_not_left (L R : Tree) (hd : Disjoint L.leaves R.leaves) :
    L.leaves ∪ R.leaves ∉ L.clades := by
  intro h
  obtain ⟨x, hx⟩ := R.leaves_nonempty
  have hL := clade_subset L _ h (Finset.mem_union_right _ hx)
  exact Finset.disjoint_left.mp hd hL hx

theorem root_not_right (L R : Tree) (hd : Disjoint L.leaves R.leaves) :
    L.leaves ∪ R.leaves ∉ R.clades := by
  intro h
  obtain ⟨x, hx⟩ := L.leaves_nonempty
  have hR := clade_subset R _ h (Finset.mem_union_left _ hx)
  exact Finset.disjoint_left.mp hd hx hR

theorem clades_not_both (L R : Tree) (hd : Disjoint L.leaves R.leaves)
    (C : Finset ℕ) : ¬ (C ∈ L.clades ∧ C ∈ R.clades) := by
  rintro ⟨hL, hR⟩
  obtain ⟨x, hx⟩ := clade_nonempty L C hL
  exact Finset.disjoint_left.mp hd
    (clade_subset L C hL hx) (clade_subset R C hR hx)

end Tree

/-- On a valid tree, the three sources of a clade at a fork are disjoint. -/
theorem indicator_fork (L R : Tree) (hd : Disjoint L.leaves R.leaves)
    (C : Finset ℕ) :
    cladeIndicator (.fork L R) C =
      ind (C = L.leaves ∪ R.leaves) + cladeIndicator L C + cladeIndicator R C := by
  classical
  have hr : ¬ (C = L.leaves ∪ R.leaves ∧ (C ∈ L.clades ∨ C ∈ R.clades)) := by
    rintro ⟨rfl, h | h⟩
    · exact Tree.root_not_left L R hd h
    · exact Tree.root_not_right L R hd h
  simp only [cladeIndicator, Tree.clades, List.mem_cons, List.mem_append]
  rw [ind_or _ _ hr, ind_or _ _ (Tree.clades_not_both L R hd C)]
  ring

/-- The vertex sum of an exact-clade indicator is the actual clade indicator.
This proves that we use marginal probabilities, not multiplicities. -/
theorem cladeSum_indicator (T : Tree) (h : T.Valid) (C : Finset ℕ) :
    T.cladeSum (fun D => ind (D = C)) = cladeIndicator T C := by
  classical
  induction T with
  | tip x => simp [Tree.cladeSum, cladeIndicator, Tree.clades, ind, eq_comm]
  | fork L R ihL ihR =>
      rcases h with ⟨hL, hR, hd⟩
      rw [Tree.cladeSum, ihL hL, ihR hR, indicator_fork L R hd]
      simp only [ind, eq_comm]
      split_ifs <;> rfl

/-- Literal vertex sums equal a sum over marginal clade indicators. -/
theorem cladeSum_eq_sum (T : Tree) (h : T.Valid) (U : Finset ℕ)
    (hU : T.leaves ⊆ U) (f : Finset ℕ → ℝ) :
    T.cladeSum f = ∑ C ∈ U.powerset, cladeIndicator T C * f C := by
  classical
  induction T with
  | tip x =>
      have hm : ({x} : Finset ℕ) ∈ U.powerset := Finset.mem_powerset.mpr hU
      simp [Tree.cladeSum, cladeIndicator, Tree.clades, ind, hm]
  | fork L R ihL ihR =>
      rcases h with ⟨hL, hR, hd⟩
      have hLU : L.leaves ⊆ U := Finset.subset_union_left.trans hU
      have hRU : R.leaves ⊆ U := Finset.subset_union_right.trans hU
      have hm : L.leaves ∪ R.leaves ∈ U.powerset := Finset.mem_powerset.mpr hU
      symm
      calc
        (∑ C ∈ U.powerset, cladeIndicator (.fork L R) C * f C) =
            ∑ C ∈ U.powerset,
              (ind (C = L.leaves ∪ R.leaves) +
                cladeIndicator L C + cladeIndicator R C) * f C := by
                  apply Finset.sum_congr rfl
                  intro C _
                  rw [indicator_fork L R hd C]
        _ = f (L.leaves ∪ R.leaves) +
              (∑ C ∈ U.powerset, cladeIndicator L C * f C) +
              (∑ C ∈ U.powerset, cladeIndicator R C * f C) := by
                simp_rw [add_mul]
                rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
                simp [ind, hm]
        _ = (.fork L R : Tree).cladeSum f := by
              rw [← ihL hL hLU, ← ihR hR hRU]
              rfl

theorem cladeSum_shares_zero (T : Tree) (i j : ℕ)
    (h : i ∉ T.leaves ∨ j ∉ T.leaves) : T.cladeSum (shares i j) = 0 := by
  classical
  induction T with
  | tip x =>
      have hn : ¬ (i ∈ ({x} : Finset ℕ) ∧ j ∈ ({x} : Finset ℕ)) := by
        simpa only [Tree.leaves] using (show ¬ (i ∈ (Tree.tip x).leaves ∧
          j ∈ (Tree.tip x).leaves) from by tauto)
      simp only [Tree.cladeSum, Tree.leaves, shares, ind, if_neg hn]
  | fork L R ihL ihR =>
      have hL : i ∉ L.leaves ∨ j ∉ L.leaves := by
        simp only [Tree.leaves, Finset.mem_union] at h
        tauto
      have hR : i ∉ R.leaves ∨ j ∉ R.leaves := by
        simp only [Tree.leaves, Finset.mem_union] at h
        tauto
      have hn : ¬ (i ∈ L.leaves ∪ R.leaves ∧ j ∈ L.leaves ∪ R.leaves) := by
        change ¬ (i ∈ (Tree.fork L R).leaves ∧ j ∈ (Tree.fork L R).leaves)
        tauto
      rw [Tree.cladeSum, ihL hL, ihR hR]
      simp only [shares, ind, if_neg hn, add_zero]

/-- All shared clades are exactly the MRCA and its ancestors. -/
theorem mrca_depth_clades (T : Tree) (h : T.Valid) (i j : ℕ)
    (hij : i ≠ j) (hi : i ∈ T.leaves) (hj : j ∈ T.leaves) :
    T.cladeSum (shares i j) = (T.mrcaDepth i j : ℝ) + 1 := by
  classical
  induction T with
  | tip x =>
      simp only [Tree.leaves, Finset.mem_singleton] at hi hj
      exact (hij (hi.trans hj.symm)).elim
  | fork L R ihL ihR =>
      rcases h with ⟨hL, hR, hd⟩
      have hroot : shares i j (L.leaves ∪ R.leaves) = 1 := by
        have hi' : i ∈ L.leaves ∪ R.leaves := hi
        have hj' : j ∈ L.leaves ∪ R.leaves := hj
        simp [shares, ind, hi', hj']
      by_cases hl : i ∈ L.leaves ∧ j ∈ L.leaves
      · have hir : i ∉ R.leaves := fun hir => Finset.disjoint_left.mp hd hl.1 hir
        have hz := cladeSum_shares_zero R i j (Or.inl hir)
        rw [Tree.cladeSum, hroot, ihL hL hl.1 hl.2, hz]
        simp [Tree.mrcaDepth, hl] <;> ring
      · by_cases hr : i ∈ R.leaves ∧ j ∈ R.leaves
        · have hil : i ∉ L.leaves := fun hil => Finset.disjoint_left.mp hd hil hr.1
          have hz := cladeSum_shares_zero L i j (Or.inl hil)
          rw [Tree.cladeSum, hroot, hz, ihR hR hr.1 hr.2]
          simp [Tree.mrcaDepth, hl, hr] <;> ring
        · have hzL := cladeSum_shares_zero L i j (by tauto)
          have hzR := cladeSum_shares_zero R i j (by tauto)
          simp [Tree.cladeSum, hroot, hzL, hzR, Tree.mrcaDepth, hl, hr]

theorem mrca_depth_bound (T : Tree) (i j : ℕ) (hij : i ≠ j)
    (hi : i ∈ T.leaves) (hj : j ∈ T.leaves) :
    T.mrcaDepth i j + 2 ≤ T.leafCount := by
  induction T with
  | tip x =>
      simp only [Tree.leaves, Finset.mem_singleton] at hi hj
      exact (hij (hi.trans hj.symm)).elim
  | fork L R ihL ihR =>
      have hLp := L.leafCount_pos
      have hRp := R.leafCount_pos
      by_cases hl : i ∈ L.leaves ∧ j ∈ L.leaves
      · have hh := ihL hl.1 hl.2
        simp only [Tree.mrcaDepth, if_pos hl, Tree.leafCount]
        omega
      · by_cases hr : i ∈ R.leaves ∧ j ∈ R.leaves
        · have hh := ihR hr.1 hr.2
          simp only [Tree.mrcaDepth, if_neg hl, if_pos hr, Tree.leafCount]
          omega
        · simp only [Tree.mrcaDepth, if_neg hl, if_neg hr, Tree.leafCount]
          omega

theorem mrca_depth_symmetric (T : Tree) (i j : ℕ) :
    T.mrcaDepth i j = T.mrcaDepth j i := by
  induction T with
  | tip x => rfl
  | fork L R ihL ihR =>
      simp only [Tree.mrcaDepth, and_comm, ihL, ihR]

end

end CladeSummary
