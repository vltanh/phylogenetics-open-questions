import UMDCBias.FiveCompleteness

/-! Complete five-taxon optimization for arbitrary nonnegative gene weights.
    Every score below is the literal minimum over gene-root placements. -/
namespace UMDCBias
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-- Pseudocaterpillar cost is exactly the number of its cherries not shared
    with the observed unrooted gene tree. -/
theorem five_pseudo_cost (i j : Fin 15) :
    Tree.umdc (fiveGene j) (fivePseudo i) + fiveShared i j = 2 := by
  fin_cases i <;> fin_cases j <;> decide

/-- All 105 candidates are compared, not just a preselected shape class. -/
theorem five_candidate_dominance (k : Fin 105) (j : Fin 15) :
    Tree.umdc (fiveGene j) (fivePseudo (fiveUnderlying k)) ≤
      Tree.umdc (fiveGene j) (fiveSpecies k) := by
  fin_cases k <;> fin_cases j <;> decide

theorem five_nonpseudo_strict_cell (k : Fin 105)
    (hne : fiveSpecies k ≠ fivePseudo (fiveUnderlying k)) :
    ∃ j : Fin 15, 0 < fivePenalty k j := by
  have certificate : ∀ k : Fin 105,
      fiveSpecies k ≠ fivePseudo (fiveUnderlying k) →
        ∃ j : Fin 15, 0 < fivePenalty k j := by decide
  exact certificate k hne

lemma five_pseudo_expected (w : Fin 15 → ℝ) (i : Fin 15) :
    fiveExpected w (fivePseudo i) = 2*(∑ j, w j) - fivePairWeight w i := by
  unfold fiveExpected fivePairWeight
  have hp (j : Fin 15) :
      (Tree.umdc (fiveGene j) (fivePseudo i) : ℝ) = 2 - (fiveShared i j : ℝ) := by
    have hc : (Tree.umdc (fiveGene j) (fivePseudo i) : ℝ) +
        (fiveShared i j : ℝ) = 2 := by exact_mod_cast five_pseudo_cost i j
    linarith
  simp_rw [hp, mul_sub]
  rw [Finset.sum_sub_distrib]
  simp only [mul_comm (2:ℝ), Finset.sum_mul]

/-- Exact full-score decomposition; it also records every finite-data tie. -/
theorem five_score_decomposition (w : Fin 15 → ℝ) (k : Fin 105) :
    fiveExpected w (fiveSpecies k) = 2*(∑ j, w j) -
      fivePairWeight w (fiveUnderlying k) + fivePenaltyWeight w k := by
  have hc (j : Fin 15) :
      (Tree.umdc (fiveGene j) (fiveSpecies k) : ℝ) =
      (Tree.umdc (fiveGene j) (fivePseudo (fiveUnderlying k)) : ℝ) +
        (fivePenalty k j : ℝ) := by
    have hd := five_candidate_dominance k j
    have hn : Tree.umdc (fiveGene j) (fiveSpecies k) =
        Tree.umdc (fiveGene j) (fivePseudo (fiveUnderlying k)) + fivePenalty k j := by
      unfold fivePenalty
      omega
    exact_mod_cast hn
  calc
    fiveExpected w (fiveSpecies k) =
        fiveExpected w (fivePseudo (fiveUnderlying k)) + fivePenaltyWeight w k := by
      simp only [fiveExpected, fivePenaltyWeight]
      simp_rw [hc, mul_add]
      rw [Finset.sum_add_distrib]
    _ = _ := by rw [five_pseudo_expected]

lemma five_penalty_nonnegative (w : Fin 15 → ℝ) (hw : ∀ j, 0 ≤ w j)
    (k : Fin 105) : 0 ≤ fivePenaltyWeight w k := by
  unfold fivePenaltyWeight
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (hw j) (Nat.cast_nonneg _))

lemma five_penalty_positive (w : Fin 15 → ℝ) (hw : ∀ j, 0 < w j)
    (k : Fin 105) (hne : fiveSpecies k ≠ fivePseudo (fiveUnderlying k)) :
    0 < fivePenaltyWeight w k := by
  obtain ⟨j, hj⟩ := five_nonpseudo_strict_cell k hne
  unfold fivePenaltyWeight
  apply Finset.sum_pos'
  · intro i _; exact mul_nonneg (hw i).le (Nat.cast_nonneg _)
  · exact ⟨j, Finset.mem_univ j, mul_pos (hw j) (by exact_mod_cast hj)⟩

lemma five_penalty_zero_iff (w : Fin 15 → ℝ) (hw : ∀ j, 0 < w j)
    (k : Fin 105) :
    fivePenaltyWeight w k = 0 ↔ fiveSpecies k = fivePseudo (fiveUnderlying k) := by
  constructor
  · intro h
    by_contra hn
    have := five_penalty_positive w hw k hn
    linarith
  · intro h
    simp [fivePenaltyWeight, fivePenalty, h]

/-- Complete arbitrary-data characterization, including all ties. -/
theorem five_minimizer_iff_matching (w : Fin 15 → ℝ) (hw : ∀ j, 0 ≤ w j)
    (k : Fin 105) :
    FiveMinimizer w (fiveSpecies k) ↔
      (∀ i : Fin 15, fivePairWeight w i ≤ fivePairWeight w (fiveUnderlying k)) ∧
        fivePenaltyWeight w k = 0 := by
  constructor
  · intro hm
    have hzero := hm.2.2 (fivePseudo (fiveUnderlying k))
      (five_pseudo_table_valid _).1 (five_pseudo_table_valid _).2.1
    rw [five_score_decomposition, five_pseudo_expected] at hzero
    have hn := five_penalty_nonnegative w hw k
    have hz : fivePenaltyWeight w k = 0 := by linarith
    refine ⟨?_, hz⟩
    intro i
    have h := hm.2.2 (fivePseudo i) (five_pseudo_table_valid i).1
      (five_pseudo_table_valid i).2.1
    rw [five_score_decomposition, five_pseudo_expected, hz] at h
    linarith
  · rintro ⟨hmax, hzero⟩
    refine ⟨(five_species_table_valid k).1, (five_species_table_valid k).2.1, ?_⟩
    intro t ht full
    obtain ⟨i, hi⟩ := five_species_complete t ht full
    have heq : fiveExpected w t = fiveExpected w (fiveSpecies i) := by
      rw [← fiveExpected_canonical w t, hi]
    rw [heq, five_score_decomposition, five_score_decomposition, hzero]
    have hm := hmax (fiveUnderlying i)
    have hn := five_penalty_nonnegative w hw i
    linarith

/-- With full support, the global minimizers are exactly the maximum-weight
    compatible split pairs, rooted at the remaining central leaf. -/
theorem five_full_support_minimizers (w : Fin 15 → ℝ) (hw : ∀ j, 0 < w j)
    (s : Tree (Fin 5)) (hs : s.Valid) (full : s.taxa = Finset.univ) :
    FiveMinimizer w s ↔ ∃ i : Fin 15, s.canonical = fivePseudo i ∧
      ∀ j : Fin 15, fivePairWeight w j ≤ fivePairWeight w i := by
  constructor
  · intro hm
    obtain ⟨k, hk⟩ := five_species_complete s hs full
    have heq : fiveExpected w (fiveSpecies k) = fiveExpected w s := by
      rw [← hk, fiveExpected_canonical]
    have hmk : FiveMinimizer w (fiveSpecies k) :=
      ⟨(five_species_table_valid k).1, (five_species_table_valid k).2.1,
        fun t ht hfull => by rw [heq]; exact hm.2.2 t ht hfull⟩
    obtain ⟨hmax, hz⟩ := (five_minimizer_iff_matching w (fun j => (hw j).le) k).mp hmk
    exact ⟨fiveUnderlying k, hk.trans ((five_penalty_zero_iff w hw k).mp hz), hmax⟩
  · rintro ⟨i, hi, hmax⟩
    refine ⟨hs, full, ?_⟩
    intro t ht hfull
    obtain ⟨k, hk⟩ := five_species_complete t ht hfull
    have heqs : fiveExpected w s = fiveExpected w (fivePseudo i) := by
      rw [← fiveExpected_canonical w s, hi]
    have heqt : fiveExpected w t = fiveExpected w (fiveSpecies k) := by
      rw [← fiveExpected_canonical w t, hk]
    rw [heqs, heqt, five_pseudo_expected, five_score_decomposition]
    have hm := hmax (fiveUnderlying k)
    have hn := five_penalty_nonnegative w (fun j => (hw j).le) k
    linarith


/-- The displayed split pairs are extracted from actual gene-tree clades. -/
theorem five_cherries_sound (j : Fin 15) :
    fiveCherries j = (fiveGene j).unrootedCherries := by
  fin_cases j <;> decide

/-- Every pair of compatible nontrivial five-taxon splits occurs in the list. -/
theorem five_cherries_complete (A B : Finset (Fin 5))
    (hA : A.card = 2) (hB : B.card = 2) (hd : Disjoint A B) :
    ∃ i : Fin 15, fiveCherries i = {A,B} := by
  have certificate : ∀ A B : Finset (Fin 5),
      A.card = 2 → B.card = 2 → Disjoint A B →
        ∃ i : Fin 15, fiveCherries i = {A,B} := by decide
  exact certificate A B hA hB hd

/-- The replacement retains the full unrooted topology of each candidate. -/
theorem five_dominating_root_same_unrooted (k : Fin 105) :
    ∃ r ∈ Tree.rootings (fiveSpecies k),
      r.canonical = fivePseudo (fiveUnderlying k) := by
  fin_cases k <;> decide

/-- Matching weight is exactly the sum of the two split frequencies. -/
theorem five_pair_weight_is_split_sum (w : Fin 15 → ℝ) (i : Fin 15) :
    fivePairWeight w i = ∑ A ∈ fiveCherries i, fiveSplitWeight w A := by
  simp only [fivePairWeight, fiveSplitWeight]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  unfold fiveShared
  rw [← Finset.filter_mem_eq_inter, Finset.natCast_card_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A _
  by_cases h : A ∈ fiveCherries j <;> simp [h]


/-- Every maximum-weight split pair attains the unrestricted UMDC minimum. -/
theorem five_matching_attains_minimum (w : Fin 15 → ℝ) (hw : ∀ j, 0 ≤ w j)
    (i : Fin 15) (hmax : ∀ j, fivePairWeight w j ≤ fivePairWeight w i) :
    FiveMinimizer w (fivePseudo i) ∧
      fiveExpected w (fivePseudo i) = 2*(∑ j, w j) - fivePairWeight w i := by
  refine ⟨⟨(five_pseudo_table_valid i).1, (five_pseudo_table_valid i).2.1, ?_⟩,
    five_pseudo_expected w i⟩
  intro t ht full
  obtain ⟨k, hk⟩ := five_species_complete t ht full
  have heq : fiveExpected w t = fiveExpected w (fiveSpecies k) := by
    rw [← fiveExpected_canonical w t, hk]
  rw [heq, five_pseudo_expected, five_score_decomposition]
  have hm := hmax (fiveUnderlying k)
  have hn := five_penalty_nonnegative w hw k
  linarith

end UMDCBias
