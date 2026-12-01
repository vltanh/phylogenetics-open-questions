module

public import CircularRadius.Robustness
public import CircularRadius.Certificates

@[expose] public section

set_option autoImplicit false
open scoped BigOperators

namespace CircularRadius

/-- Exact total split-length normalization, for arbitrary real split weights. -/
theorem normalized_length (i : SystemId) (w : ℕ → ℝ) :
    score coefficients i (splitMetric i w) = ∑ s ∈ system i, w s := by
  have hsplit (s : ℕ) (hs : s ∈ system i) :
      (∑ p : Coord, (coefficients i p : ℝ) * (cut s p : ℝ)) = 8 := by
    have hmem := system_subset_universe i hs
    have hvalid : s ≠ 0 ∧ s < 16 := by simpa [splitUniverse] using hmem
    have h := (normalized_strict_consistency i ⟨s, hvalid.2⟩ hvalid.1).1 hs
    unfold integerScore at h
    exact_mod_cast h
  calc
    score coefficients i (splitMetric i w) =
        (∑ s ∈ system i, w s * (∑ p : Coord, (coefficients i p : ℝ) * (cut s p : ℝ))) / 8 := by
      unfold score splitMetric
      rw [dot_split_sum]
    _ = (∑ s ∈ system i, w s * 8) / 8 := by
      congr 1
      apply Finset.sum_congr rfl
      intro s hs
      rw [hsplit s hs]
    _ = ∑ s ∈ system i, w s := by
      rw [← Finset.sum_mul]
      ring

theorem canonical_has_third_radius : HasRadius coefficients (1 / 3) :=
  certified_has_third_radius coefficients radius_certificate

theorem exact_input_unique
    (i : SystemId) (w : ℕ → ℝ) (m : ℝ) (hm : 0 < m)
    (hw : ∀ s ∈ system i, m ≤ w s) :
    ∀ j : SystemId, j ≠ i →
      score coefficients i (splitMetric i w) < score coefficients j (splitMetric i w) := by
  exact canonical_has_third_radius i w m 0 (splitMetric i w) hm hw
    (by norm_num) (by positivity) (by intro p; simp)

theorem source_weights_lower :
    (∀ s : ℕ, 1 ≤ weightsS s) ∧ (∀ s : ℕ, 1 ≤ weightsU s) := by
  constructor
  · intro s
    simp only [weightsS, weightsS3]
    split_ifs <;> norm_num
  · intro s
    simp only [weightsU, weightsU3]
    split_ifs <;> norm_num

theorem source_metric_formulas (p : Coord) :
    splitMetric witnessS weightsS p = (metricS3 p : ℝ) / 3 ∧
    splitMetric witnessU weightsU p = (metricU3 p : ℝ) / 3 := by
  constructor
  · simp only [splitMetric, weightsS, metricS3, Int.cast_sum, Int.cast_mul]
    simp_rw [div_mul_eq_mul_div]
    rw [Finset.sum_div]
  · simp only [splitMetric, weightsU, metricU3, Int.cast_sum, Int.cast_mul]
    simp_rw [div_mul_eq_mul_div]
    rw [Finset.sum_div]

theorem midpoint_is_strict_metric : StrictMetric midpoint := by
  exact positive_scaling_preserves_strict_metric midpoint6 6 midpoint_strict_integer (by norm_num)

theorem midpoint_error_bounds :
    (∀ p : Coord, |midpoint p - splitMetric witnessS weightsS p| ≤ 1 / 3) ∧
    (∀ p : Coord, |midpoint p - splitMetric witnessU weightsU p| ≤ 1 / 3) := by
  have hbound (p : Coord) : |(metricS3 p : ℝ) - (metricU3 p : ℝ)| ≤ 2 := by
    exact_mod_cast boundary_error p
  constructor
  · intro p
    rw [(source_metric_formulas p).1]
    have heq : midpoint p - (metricS3 p : ℝ) / 3 =
        ((metricU3 p : ℝ) - (metricS3 p : ℝ)) / 6 := by
      simp only [midpoint, midpoint6, Int.cast_add]
      ring
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_sub_comm]
    calc
      |(metricS3 p : ℝ) - (metricU3 p : ℝ)| / 6 ≤ 2 / 6 :=
        div_le_div_of_nonneg_right (hbound p) (by norm_num)
      _ = 1 / 3 := by norm_num
  · intro p
    rw [(source_metric_formulas p).2]
    have heq : midpoint p - (metricU3 p : ℝ) / 3 =
        ((metricS3 p : ℝ) - (metricU3 p : ℝ)) / 6 := by
      simp only [midpoint, midpoint6, Int.cast_add]
      ring
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    calc
      |(metricS3 p : ℝ) - (metricU3 p : ℝ)| / 6 ≤ 2 / 6 :=
        div_le_div_of_nonneg_right (hbound p) (by norm_num)
      _ = 1 / 3 := by norm_num

theorem midpoint_scores :
    score coefficients witnessS midpoint = 37 / 4 ∧
    score coefficients witnessU midpoint = 37 / 4 ∧
    ∀ i : SystemId, 37 / 4 ≤ score coefficients i midpoint := by
  have hformula (i : SystemId) :
      score coefficients i midpoint = (integerScore coefficients i midpoint6 : ℝ) / 48 :=
    score_of_sixth_integer_data coefficients i midpoint6
  obtain ⟨hS, hU, hbound⟩ := midpoint_integer_scores
  refine ⟨?_, ?_, ?_⟩
  · rw [hformula, hS]
    norm_num
  · rw [hformula, hU]
    norm_num
  · intro i
    rw [hformula]
    have h : (444 : ℝ) ≤ (integerScore coefficients i midpoint6 : ℝ) := by
      exact_mod_cast hbound i
    linarith

/-- Information-theoretic upper bound. The observed input is a strict metric;
the conclusion applies to every deterministic exact-support recovery rule. -/
theorem no_reconstruction_above_third
    (reconstruct : (Coord → ℝ) → SystemId) (r : ℝ) (hr : 1 / 3 < r) :
    ¬ReconstructionHasRadius reconstruct r := by
  intro h
  have hS := h witnessS weightsS 1 (1 / 3) midpoint (by norm_num)
    (by intro s hs; exact source_weights_lower.1 s) (by norm_num)
    (by simpa using hr) midpoint_error_bounds.1 midpoint_is_strict_metric
  have hU := h witnessU weightsU 1 (1 / 3) midpoint (by norm_num)
    (by intro s hs; exact source_weights_lower.2 s) (by norm_num)
    (by simpa using hr) midpoint_error_bounds.2 midpoint_is_strict_metric
  exact minimum_split_difference.2.2 (hS.symm.trans hU)

theorem canonical_no_larger_radius (r : ℝ) (hr : 1 / 3 < r) :
    ¬HasRadius coefficients r := by
  intro h
  have hlt := h witnessS weightsS 1 (1 / 3) midpoint (by norm_num)
    (by intro s hs; exact source_weights_lower.1 s) (by norm_num)
    (by simpa using hr) midpoint_error_bounds.1 witnessU
    (Ne.symm minimum_split_difference.2.2)
  rw [midpoint_scores.1, midpoint_scores.2.1] at hlt
  exact (lt_irrefl (37 / 4 : ℝ)) hlt

theorem canonical_exact_third_radius : ExactThirdRadius coefficients :=
  ⟨canonical_has_third_radius, canonical_no_larger_radius⟩

/-- The counterexample includes the genuine orbit, literal tour average,
normalization, equivariance, exact safety radius, and the false predicted gap. -/
theorem circular_radius_counterexample :
    orbit.card = 30 ∧
    (Finset.univ.image system = orbit) ∧ Function.Injective system ∧
    (∀ i : SystemId, (compatibleTours i).card = 2) ∧
    (∀ (i : SystemId) (p : Coord),
      (coefficients i p : ℚ) / 8 = canonicalCoefficient i p) ∧
    NormalizedStrictlyConsistent coefficients ∧ RelabellingInvariant coefficients ∧
    ExactThirdRadius coefficients ∧
    (∀ i j : SystemId, i ≠ j → 1 ≤ (system i \ system j).card) ∧
    (system witnessS \ system witnessU).card = 1 ∧ witnessS ≠ witnessU := by
  exact ⟨orbit_card, enumeration_complete.1, enumeration_complete.2,
    tour_counts.2, canonical_coefficient_identity, normalized_strict_consistency,
    relabelling_invariance, canonical_exact_third_radius,
    minimum_split_difference.1, minimum_split_difference.2.1, minimum_split_difference.2.2⟩

end CircularRadius
