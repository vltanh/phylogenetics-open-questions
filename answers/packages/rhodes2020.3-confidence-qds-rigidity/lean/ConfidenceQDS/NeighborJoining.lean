import ConfidenceQDS.Defs

namespace ConfidenceQDS

private noncomputable def distanceTable (t : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 8, 14, 18, 20, 20;
     8, 0, 14, 2 * t + 16, 20, 2 * t + 18;
     14, 14, 0, 2 * t + 14, 18, 2 * t + 16;
     18, 2 * t + 16, 2 * t + 14, 0, 14, 14;
     20, 20, 18, 14, 0, 8;
     20, 2 * t + 18, 2 * t + 16, 14, 8, 0]

set_option maxHeartbeats 700000 in
private theorem example_distance_table (t : ℝ) (x y : Fin 6) :
    exampleDistance t x y = distanceTable t x y := by
  fin_cases x <;> fin_cases y <;>
    norm_num [exampleDistance, distanceTable, distance, contribution, exampleWeight,
      Distinct4, Together, Fin.sum_univ_succ] <;>
    (try simp (disch := decide +kernel) only [if_pos, if_neg]) <;> ring

/-- Substitute the displayed-quartet distances into the six-taxon NJ criterion. -/
theorem nj_table (t : ℝ) (k : Fin 15) : njCriterion t k = criterionTable t k := by
  fin_cases k <;>
    norm_num [njCriterion, criterionTable, pairAt, example_distance_table, distanceTable,
      Fin.sum_univ_succ] <;> ring

theorem nj_minimum_below (t : ℝ) (ht : 0 < t) (h7 : t < 7) (k : Fin 15) :
    IsNJMinimum t k ↔ k = 0 ∨ k = 14 := by
  constructor
  · intro h
    have h0 := h 0
    simp only [nj_table] at h0
    fin_cases k <;> norm_num [criterionTable] at h0 <;> norm_num <;> linarith
  · rintro (rfl | rfl) <;> intro j <;> simp only [nj_table]
    · fin_cases j <;> norm_num [criterionTable] <;> linarith
    · fin_cases j <;> norm_num [criterionTable] <;> linarith

theorem nj_minimum_tie (k : Fin 15) :
    IsNJMinimum 7 k ↔ k = 0 ∨ k = 5 ∨ k = 13 ∨ k = 14 := by
  constructor
  · intro h
    have h0 := h 0
    simp only [nj_table] at h0
    fin_cases k <;> norm_num [criterionTable] at h0 <;> norm_num
  · rintro (rfl | rfl | rfl | rfl) <;> intro j <;>
      simp only [nj_table] <;> fin_cases j <;> norm_num [criterionTable]

theorem nj_minimum_above (t : ℝ) (ht : 7 < t) (k : Fin 15) :
    IsNJMinimum t k ↔ k = 5 ∨ k = 13 := by
  constructor
  · intro h
    have h5 := h 5
    simp only [nj_table] at h5
    fin_cases k <;> norm_num [criterionTable] at h5 <;> norm_num <;> linarith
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

private theorem distance_div (t : ℝ) (x y : Fin 6) :
    distance (fun Q => exampleWeight t Q / t) Fin.val x y =
      distance (exampleWeight t) Fin.val x y / t := by
  unfold distance
  simp only [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  unfold contribution
  split_ifs <;> simp

private theorem normalized_distance (t : ℝ) (x y : Fin 6) :
    normalizedDistance t x y =
      (exampleDistance t x y - (if x = y then 0 else 8)) / t +
        (if x = y then 0 else 8) := by
  by_cases h : x = y <;> simp [normalizedDistance, exampleDistance, h, distance_div]

/-- Rescaling the confidence weights adds a common affine change to all NJ
criteria, so it cannot remove the wrong first merge. -/
theorem normalized_criterion_formula (t : ℝ) (ht : t ≠ 0) (k : Fin 15) :
    normalizedCriterion t k = (njCriterion t k + 48) / t - 48 := by
  have hoff (x : Fin 6) : (∑ z : Fin 6, if x = z then (0 : ℝ) else 8) = 40 := by
    fin_cases x <;> norm_num [Fin.sum_univ_succ]
  have hpair : (pairAt k).1 ≠ (pairAt k).2 := by
    fin_cases k <;> decide +kernel
  unfold normalizedCriterion njCriterion
  simp only [normalized_distance, hpair, if_false, Finset.sum_add_distrib]
  simp only [← Finset.sum_div, Finset.sum_sub_distrib, hoff]
  simp only [div_eq_mul_inv]
  ring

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
