import ConfidenceQDS.Defs

namespace ConfidenceQDS

/-- Exact calculation from the displayed quartets, not from an assumed
distance table.  `norm_num`/`ring` produce kernel proof terms; native decision
or an externally trusted numerical computation is not used. -/
theorem nj_table (t : ℝ) (k : Fin 15) : njCriterion t k = criterionTable t k := by
  fin_cases k <;>
    norm_num [njCriterion, criterionTable, pairAt, exampleDistance, distance,
      contribution, exampleWeight, Distinct4, Together, Fin.sum_univ_succ] <;> ring

theorem nj_minimum_below (t : ℝ) (ht : 0 < t) (h7 : t < 7) (k : Fin 15) :
    IsNJMinimum t k ↔ k = 0 ∨ k = 14 := by
  constructor
  · intro h
    have h0 := h 0
    simp only [nj_table] at h0
    fin_cases k <;> norm_num [criterionTable] at h0 ⊢ <;> linarith
  · rintro (rfl | rfl) <;> intro j <;> simp only [nj_table]
    · fin_cases j <;> norm_num [criterionTable] <;> linarith
    · fin_cases j <;> norm_num [criterionTable] <;> linarith

theorem nj_minimum_tie (k : Fin 15) :
    IsNJMinimum 7 k ↔ k = 0 ∨ k = 5 ∨ k = 13 ∨ k = 14 := by
  constructor
  · intro h
    have h0 := h 0
    simp only [nj_table] at h0
    fin_cases k <;> norm_num [criterionTable] at h0 ⊢
  · rintro (rfl | rfl | rfl | rfl) <;> intro j <;>
      simp only [nj_table] <;> fin_cases j <;> norm_num [criterionTable]

theorem nj_minimum_above (t : ℝ) (ht : 7 < t) (k : Fin 15) :
    IsNJMinimum t k ↔ k = 5 ∨ k = 13 := by
  constructor
  · intro h
    have h5 := h 5
    simp only [nj_table] at h5
    fin_cases k <;> norm_num [criterionTable] at h5 ⊢ <;> linarith
  · rintro (rfl | rfl) <;> intro j <;> simp only [nj_table]
    · fin_cases j <;> norm_num [criterionTable] <;> linarith
    · fin_cases j <;> norm_num [criterionTable] <;> linarith

theorem example_weights_positive (t : ℝ) (ht : 0 < t) (Q : Finset (Fin 6)) :
    0 < exampleWeight t Q := by
  unfold exampleWeight
  split_ifs <;> positivity

theorem normalized_weights_valid (t : ℝ) (ht : 7 < t) (Q : Finset (Fin 6)) :
    0 < exampleWeight t Q / t ∧ exampleWeight t Q / t ≤ 1 := by
  have ht0 : 0 < t := by linarith
  have htne : t ≠ 0 := ne_of_gt ht0
  unfold exampleWeight
  split_ifs
  · simp [htne]
  · constructor
    · positivity
    · apply (div_le_iff₀ ht0).mpr
      linarith

/-- Rescaling the confidence weights adds a common affine change to all NJ
criteria, so it cannot remove the wrong first merge. -/
theorem normalized_criterion_formula (t : ℝ) (ht : t ≠ 0) (k : Fin 15) :
    normalizedCriterion t k = (njCriterion t k + 48) / t - 48 := by
  rw [nj_table]
  fin_cases k <;>
    norm_num [normalizedCriterion, criterionTable, pairAt, normalizedDistance,
      distance, contribution, exampleWeight, Distinct4, Together,
      Fin.sum_univ_succ] <;> field_simp [ht] <;> ring

theorem normalized_minimum_iff (t : ℝ) (ht : 0 < t) (k : Fin 15) :
    IsNormalizedMinimum t k ↔ IsNJMinimum t k := by
  have htne : t ≠ 0 := ne_of_gt ht
  unfold IsNormalizedMinimum IsNJMinimum
  simp only [normalized_criterion_formula t htne,
    sub_le_sub_iff_right, div_le_div_iff_of_pos_right ht, add_le_add_iff_right]

theorem normalized_wrong_first_merge (t : ℝ) (ht : 7 < t) (k : Fin 15) :
    IsNormalizedMinimum t k ↔ k = 5 ∨ k = 13 := by
  rw [normalized_minimum_iff t (by linarith), nj_minimum_above t ht]

/-- The two allowed merges in the failure range are not either true cherry.
Pair indices 0 and 14 are 01 and 45; 5 and 13 are 12 and 35. -/
theorem wrong_pairs_are_noncherries (k : Fin 15) (h : k = 5 ∨ k = 13) :
    pairAt k ≠ (0,1) ∧ pairAt k ≠ (4,5) := by
  rcases h with rfl | rfl <;> norm_num [pairAt]

end ConfidenceQDS
