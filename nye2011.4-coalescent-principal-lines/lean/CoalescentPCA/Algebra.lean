import CoalescentPCA.Defs

/-! Exact empirical, threshold, and covariance algebra.

Tripod geometry and probabilistic limit theorems are stated separately in the
manuscript. The elementary deterministic two-ray optimizer is also related to
the existing nye2017.5 package (PR #373); the new use here is its application to
the coalescent law and the original random consensus anchor. No compilation or
kernel verification is asserted for this source draft. -/

noncomputable section
namespace CoalescentPCA

theorem pair_coordinate_difference (j k : Fin 3) (hjk : j ≠ k)
    (ray : Fin 3) (r : ℝ) :
    pairCoordinate j k ray r =
      (if ray = j then r else 0) - (if ray = k then r else 0) := by
  by_cases hj : ray = j
  · subst ray
    simp [pairCoordinate, hjk]
  · by_cases hk : ray = k
    · simp [pairCoordinate, hj, hk]
    · simp [pairCoordinate, hj, hk]

theorem pair_coordinate_square (j k : Fin 3) (hjk : j ≠ k)
    (ray : Fin 3) (r : ℝ) :
    pairCoordinate j k ray r ^ 2 =
      (if ray = j then r ^ 2 else 0) + (if ray = k then r ^ 2 else 0) := by
  by_cases hj : ray = j
  · subst ray
    simp [pairCoordinate, hjk]
  · by_cases hk : ray = k
    · simp [pairCoordinate, hj, hk]
    · simp [pairCoordinate, hj, hk]

theorem sample_mean_centered_square {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ) (a : ℝ) :
    sampleMean (fun i => (f i - a) ^ 2) =
      sampleMean (fun i => f i ^ 2) - 2 * a * sampleMean f + a ^ 2 := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card ι ≠ 0)
  have hsum : (∑ i, (f i - a) ^ 2) =
      (∑ i, f i ^ 2) - 2 * a * (∑ i, f i) + (Fintype.card ι : ℝ) * a ^ 2 := by
    calc
      (∑ i, (f i - a) ^ 2) = (∑ i, (f i ^ 2 - 2 * a * f i + a ^ 2)) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp
  unfold sampleMean
  rw [hsum]
  field_simp [hc]
  <;> ring

theorem empirical_projection_mean_eq {ι : Type*} [Fintype ι]
    (J : ι → Fin 3) (R : ι → ℝ) (j k : Fin 3) (hjk : j ≠ k) :
    empiricalProjectionMean J R j k = rayMoment J R j 1 - rayMoment J R k 1 := by
  unfold empiricalProjectionMean rayMoment
  simp_rw [pair_coordinate_difference j k hjk]
  simp [sampleMean, Finset.sum_sub_distrib, sub_div]

theorem empirical_projection_second_eq {ι : Type*} [Fintype ι]
    (J : ι → Fin 3) (R : ι → ℝ) (j k : Fin 3) (hjk : j ≠ k) :
    sampleMean (fun i => pairCoordinate j k (J i) (R i) ^ 2) =
      rayMoment J R j 2 + rayMoment J R k 2 := by
  unfold rayMoment
  simp_rw [pair_coordinate_square j k hjk]
  simp [sampleMean, Finset.sum_add_distrib, add_div]

/-- The actual finite-sample source objective, not an assumed score formula. -/
theorem empirical_projected_score_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    (J : ι → Fin 3) (R : ι → ℝ) (j k : Fin 3) (hjk : j ≠ k) (a : ℝ) :
    empiricalProjectedScore J R j k a =
      pairScore (rayMoment J R j 2) (rayMoment J R k 2)
        (rayMoment J R j 1) (rayMoment J R k 1) a := by
  unfold empiricalProjectedScore
  rw [sample_mean_centered_square,
    empirical_projection_second_eq J R j k hjk]
  change rayMoment J R j 2 + rayMoment J R k 2 -
      2 * a * empiricalProjectionMean J R j k + a ^ 2 = _
  rw [empirical_projection_mean_eq J R j k hjk]
  rfl

/-- Centering removes dependence on the anchor along the same line. -/
theorem empirical_centering_identity {ι : Type*} [Fintype ι] [Nonempty ι]
    (J : ι → Fin 3) (R : ι → ℝ) (j k : Fin 3) (a : ℝ) :
    empiricalProjectedVariance J R j k =
      empiricalProjectedScore J R j k a - (empiricalProjectionMean J R j k - a) ^ 2 := by
  unfold empiricalProjectedVariance empiricalProjectedScore
  rw [sample_mean_centered_square, sample_mean_centered_square]
  unfold empiricalProjectionMean
  ring

theorem empirical_centered_pair_score_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    (J : ι → Fin 3) (R : ι → ℝ) (j k : Fin 3) (hjk : j ≠ k) :
    empiricalProjectedVariance J R j k =
      rayMoment J R j 2 + rayMoment J R k 2 -
        (rayMoment J R j 1 - rayMoment J R k 1) ^ 2 := by
  rw [empirical_centering_identity J R j k 0,
    empirical_projected_score_eq J R j k hjk 0,
    empirical_projection_mean_eq J R j k hjk]
  simp [pairScore]

theorem fixed_center_remainder (s m T : ℝ) :
    (s - 2 * T * m + T ^ 2) - (s - m ^ 2) = (m - T) ^ 2 := by
  ring

theorem max_folded_identity (x y : ℝ) :
    max x y = (x + y) / 2 + |x - y| / 2 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem min_folded_identity (x y : ℝ) :
    min x y = (x + y) / 2 - |x - y| / 2 := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem ray_zero_score_is_maximum (S0 S1 S2 M0 M1 M2 a : ℝ) :
    bestRayZeroScore S0 S1 S2 M0 M1 M2 a =
      max (pairScore S0 S1 M0 M1 a) (pairScore S0 S2 M0 M2 a) := by
  by_cases h : S1 + 2 * a * M1 ≤ S2 + 2 * a * M2
  · have hp : pairScore S0 S1 M0 M1 a ≤ pairScore S0 S2 M0 M2 a := by
      unfold pairScore
      nlinarith
    rw [bestRayZeroScore, max_eq_right h, max_eq_right hp]
    unfold pairScore
    ring
  · have hrev := le_of_not_ge h
    have hp : pairScore S0 S2 M0 M2 a ≤ pairScore S0 S1 M0 M1 a := by
      unfold pairScore
      nlinarith
    rw [bestRayZeroScore, max_eq_left hrev, max_eq_left hp]
    unfold pairScore
    ring

theorem ray_zero_score_folded (S0 S1 S2 M0 M1 M2 a : ℝ) :
    bestRayZeroScore S0 S1 S2 M0 M1 M2 a =
      S0 - 2 * a * M0 + a ^ 2 + (S1 + S2) / 2 + a * (M1 + M2) +
        |(S1 - S2) / 2 + a * (M1 - M2)| := by
  rw [bestRayZeroScore, max_folded_identity]
  have habs : |S1 + 2 * a * M1 - (S2 + 2 * a * M2)| / 2 =
      |(S1 - S2) / 2 + a * (M1 - M2)| := by
    calc
      |S1 + 2 * a * M1 - (S2 + 2 * a * M2)| / 2 =
          |(S1 + 2 * a * M1 - (S2 + 2 * a * M2)) / 2| := by
        rw [abs_div]
        norm_num
      _ = _ := by
        congr 1
        ring
  rw [habs]
  ring

theorem origin_score_complement (S0 S1 S2 : ℝ) :
    bestOriginScore S0 S1 S2 = S0 + S1 + S2 - min S0 (min S1 S2) := by
  simp only [bestOriginScore, max_def, min_def]
  split_ifs <;> linarith

theorem origin_score_when_concordant_largest (S0 S1 S2 : ℝ)
    (h1 : S1 ≤ S0) (h2 : S2 ≤ S0) :
    bestOriginScore S0 S1 S2 = S0 + max S1 S2 := by
  have hmin : min S1 S2 ≤ S0 := le_trans (min_le_left _ _) h1
  rw [origin_score_complement, min_eq_right hmin]
  rcases le_total S1 S2 with h | h
  · rw [min_eq_left h, max_eq_right h]
    ring
  · rw [min_eq_right h, max_eq_left h]
    ring

theorem residual_minimum_when_concordant_largest (S0 S1 S2 : ℝ)
    (h1 : S1 ≤ S0) : min S0 (min S1 S2) = min S1 S2 := by
  exact min_eq_right (le_trans (min_le_left _ _) h1)

theorem moment_mass_one (T u : ℝ) : conMoment T u 0 + 2 * disMoment u 0 = 1 := by
  norm_num [conMoment, disMoment]
  <;> ring

theorem moment_first_difference (T u : ℝ) :
    conMoment T u 1 - disMoment u 1 = T := by
  norm_num [conMoment, disMoment]
  <;> ring

theorem moment_total_second (T u : ℝ) :
    conMoment T u 2 + 2 * disMoment u 2 = T ^ 2 + 2 := by
  norm_num [conMoment, disMoment]
  <;> ring

theorem concordant_second_gap (T u : ℝ) :
    conMoment T u 2 - disMoment u 2 = T ^ 2 + 2 - 2 * u := by
  norm_num [conMoment, disMoment]
  <;> ring

theorem concordant_second_strict (T u : ℝ) (hT : 0 < T) (hu : u ≤ 1) :
    disMoment u 2 < conMoment T u 2 := by
  have hs : 0 < T ^ 2 := sq_pos_of_ne_zero (ne_of_gt hT)
  have hgap := concordant_second_gap T u
  linarith

theorem majority_threshold (T u : ℝ) :
    (1 / 2 : ℝ) < conMoment T u 0 ↔ u < 3 / 4 := by
  norm_num [conMoment]
  constructor <;> linarith

theorem population_pair_score_polynomial (T u a : ℝ) :
    populationPairScore T u a = T ^ 2 + 2 - 2 * u / 3 - 2 * a * T + a ^ 2 := by
  norm_num [populationPairScore, pairScore, conMoment, disMoment]
  <;> ring

theorem critical_concordant_probability (T : ℝ) :
    conMoment T (3 / 4) 0 = 1 / 2 := by
  norm_num [conMoment]

theorem critical_conditional_mean (T : ℝ) :
    conditionalConcordantMean T (3 / 4) = 2 * T + 1 / 2 := by
  norm_num [conditionalConcordantMean, conMoment]
  <;> ring

theorem critical_origin_score (T : ℝ) :
    populationPairScore T (3 / 4) 0 = criticalOriginValue T := by
  rw [population_pair_score_polynomial]
  unfold criticalOriginValue
  ring

theorem critical_majority_score (T : ℝ) :
    populationPairScore T (3 / 4) (conditionalConcordantMean T (3 / 4)) =
      criticalMajorityValue T := by
  rw [critical_conditional_mean, population_pair_score_polynomial]
  unfold criticalMajorityValue
  ring

theorem critical_score_jump (T : ℝ) :
    criticalMajorityValue T - criticalOriginValue T = T + 1 / 4 := by
  unfold criticalMajorityValue criticalOriginValue
  ring

theorem critical_score_jump_positive (T : ℝ) (hT : 0 ≤ T) :
    criticalOriginValue T < criticalMajorityValue T := by
  have h := critical_score_jump T
  linarith

/-- The Fréchet radius is derived geometrically in the paper. Here the exact
score at its positive-ray value is computed without a statistical assumption. -/
theorem frechet_anchor_score (T u : ℝ) :
    populationPairScore T u (T - u / 3) = 2 - 2 * u / 3 + u ^ 2 / 9 := by
  rw [population_pair_score_polynomial]
  ring

theorem critical_frechet_score (T : ℝ) :
    populationPairScore T (3 / 4) (T - 1 / 4) = 25 / 16 := by
  rw [population_pair_score_polynomial]
  ring

theorem centered_population_score (T u : ℝ) :
    conMoment T u 2 + disMoment u 2 -
      (conMoment T u 1 - disMoment u 1) ^ 2 = 2 - 2 * u / 3 := by
  norm_num [conMoment, disMoment]
  <;> ring

theorem centered_population_preference (T u : ℝ) (hu : u < 1) :
    2 * disMoment u 2 < conMoment T u 2 + disMoment u 2 -
      (conMoment T u 1 - disMoment u 1) ^ 2 := by
  rw [centered_population_score]
  norm_num [disMoment]
  linarith

theorem critical_centered_score (T : ℝ) :
    conMoment T (3 / 4) 2 + disMoment (3 / 4) 2 -
      (conMoment T (3 / 4) 1 - disMoment (3 / 4) 1) ^ 2 = 3 / 2 := by
  rw [centered_population_score]
  norm_num

/-- Symmetric and antisymmetric Gaussian coordinates have zero covariance.
Independence requires joint normality and is a probability step in the paper. -/
theorem discordant_average_difference_covariance (T u : ℝ) :
    covarianceForm (secondMomentCovariance T u)
      ![0, 1 / 2, 1 / 2] ![0, 1 / 2, -(1 / 2)] = 0 := by
  norm_num [covarianceForm, secondMomentCovariance, mscMoment,
    conMoment, disMoment, Fin.sum_univ_succ]
  <;> ring

theorem discordant_average_variance (T u : ℝ) :
    covarianceForm (secondMomentCovariance T u)
      ![0, 1 / 2, 1 / 2] ![0, 1 / 2, 1 / 2] = 4 * u - 4 * u ^ 2 / 9 := by
  norm_num [covarianceForm, secondMomentCovariance, mscMoment,
    conMoment, disMoment, Fin.sum_univ_succ]
  <;> ring

theorem discordant_half_difference_variance (T u : ℝ) :
    covarianceForm (secondMomentCovariance T u)
      ![0, 1 / 2, -(1 / 2)] ![0, 1 / 2, -(1 / 2)] = 4 * u := by
  norm_num [covarianceForm, secondMomentCovariance, mscMoment,
    conMoment, disMoment, Fin.sum_univ_succ]
  <;> ring

theorem root_score_average_variance (T u : ℝ) :
    covarianceForm (secondMomentCovariance T u)
      ![1, 1 / 2, 1 / 2] ![1, 1 / 2, 1 / 2] =
      T ^ 4 + 12 * T ^ 2 + 24 - 12 * u - (T ^ 2 + 2 - 2 * u / 3) ^ 2 := by
  norm_num [covarianceForm, secondMomentCovariance, mscMoment,
    conMoment, disMoment, Fin.sum_univ_succ]
  <;> ring

theorem root_score_average_difference_covariance (T u : ℝ) :
    covarianceForm (secondMomentCovariance T u)
      ![1, 1 / 2, 1 / 2] ![0, 1 / 2, -(1 / 2)] = 0 := by
  norm_num [covarianceForm, secondMomentCovariance, mscMoment,
    conMoment, disMoment, Fin.sum_univ_succ]
  <;> ring

theorem anchored_discordant_half_difference_variance (u a : ℝ) :
    2 * (disMoment u 4 / 4 + a * disMoment u 3 + a ^ 2 * disMoment u 2) =
      4 * u * (1 + a + a ^ 2 / 3) := by
  norm_num [disMoment]
  <;> ring

theorem centered_symmetric_variance (T u : ℝ) :
    conMoment T u 4 - 4 * T * conMoment T u 3 + 4 * T ^ 2 * conMoment T u 2 +
      2 * (disMoment u 4 / 4 + T * disMoment u 3 + T ^ 2 * disMoment u 2) -
      (populationPairScore T u T - T ^ 2) ^ 2 =
      20 - 28 * u / 3 - 4 * T * u - 16 * T ^ 2 * u / 3 - 4 * u ^ 2 / 9 := by
  norm_num [populationPairScore, pairScore, conMoment, disMoment]
  <;> ring

theorem conditional_mean_equation (T u : ℝ) (hp : conMoment T u 0 ≠ 0) :
    conditionalConcordantMean T u * conMoment T u 0 = conMoment T u 1 := by
  unfold conditionalConcordantMean
  exact div_mul_cancel₀ _ hp

theorem star_covariance_entries (j k : Fin 3) :
    secondMomentCovariance 0 1 j k = if j = k then 68 / 9 else -(4 / 9) := by
  fin_cases j <;> fin_cases k <;>
    norm_num [secondMomentCovariance, mscMoment, conMoment, disMoment]

/-- The common Gaussian component has variance 20/9, while the centered
independent-normal component has covariance 8*(delta(j,k)-1/3). -/
theorem star_covariance_decomposition (j k : Fin 3) :
    secondMomentCovariance 0 1 j k =
      20 / 9 + 8 * ((if j = k then 1 else 0) - (1 / 3 : ℝ)) := by
  rw [star_covariance_entries]
  split_ifs <;> norm_num

theorem minimum_common_shift (a x y z : ℝ) :
    min (a + x) (min (a + y) (a + z)) = a + min x (min y z) := by
  simp only [min_def]
  split_ifs <;> linarith

theorem star_score_decomposition (a x y z : ℝ) (h : x + y + z = 0) :
    bestOriginScore (a + x) (a + y) (a + z) = 2 * a - min x (min y z) := by
  rw [origin_score_complement, minimum_common_shift]
  linarith

/-- Entire geodesic lines have affine pendant coordinates. A coordinate that
stays nonnegative on the whole real parameter line must have zero velocity. -/
theorem nonnegative_affine_velocity_eq_zero (b v : ℝ)
    (h : ∀ t : ℝ, 0 ≤ b + t * v) : v = 0 := by
  by_contra hv
  have hbad := h (-(b + 1) / v)
  have heq : b + (-(b + 1) / v) * v = -1 := by
    field_simp [hv]
    <;> ring
  rw [heq] at hbad
  norm_num at hbad

end CoalescentPCA
end
