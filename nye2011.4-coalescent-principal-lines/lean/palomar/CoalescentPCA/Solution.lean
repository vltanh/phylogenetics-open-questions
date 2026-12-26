import Mathlib

noncomputable section
namespace CoalescentPCAChallenge
section Defs
/-! Definitions for the three-taxon coalescent principal-line calculation.

The density-to-moment calculation and probability limit theorems are separate
mathematical steps. These definitions expose the actual empirical objective and
the explicit moment table used in those steps. No probabilistic oracle or new
foundational assumption is introduced. This is an uncompiled, source-reviewed proof draft. -/


/-- Sub-probability moments of the concordant ray, orders zero through four;
`u = exp (-T)` in the coalescent model. -/
def conMoment (T u : ℝ) : Fin 5 → ℝ :=
  ![1 - 2 * u / 3, T + u / 3, T ^ 2 + 2 - 4 * u / 3,
    T ^ 3 + 6 * T + 2 * u, T ^ 4 + 12 * T ^ 2 + 24 - 16 * u]

/-- Sub-probability moments on either discordant ray. -/
def disMoment (u : ℝ) : Fin 5 → ℝ :=
  ![u / 3, u / 3, 2 * u / 3, 2 * u, 8 * u]

def mscMoment (T u : ℝ) (ray : Fin 3) (k : Fin 5) : ℝ :=
  if ray = 0 then conMoment T u k else disMoment u k

def sampleMean {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ :=
  (∑ i, f i) / (Fintype.card ι : ℝ)

def rayMoment {ι : Type*} [Fintype ι] (J : ι → Fin 3) (R : ι → ℝ)
    (ray : Fin 3) (k : ℕ) : ℝ :=
  sampleMean (fun i => if J i = ray then R i ^ k else 0)

/-- Signed coordinate of the nearest point on the complete two-ray line.
The metric verification is the tripod projection argument in the manuscript. -/
def pairCoordinate (j k ray : Fin 3) (r : ℝ) : ℝ :=
  if ray = j then r else if ray = k then -r else 0

def empiricalProjectionMean {ι : Type*} [Fintype ι]
    (J : ι → Fin 3) (R : ι → ℝ) (j k : Fin 3) : ℝ :=
  sampleMean (fun i => pairCoordinate j k (J i) (R i))

/-- Nye's projected squared distances from a specified anchor coordinate. -/
def empiricalProjectedScore {ι : Type*} [Fintype ι]
    (J : ι → Fin 3) (R : ι → ℝ) (j k : Fin 3) (a : ℝ) : ℝ :=
  sampleMean (fun i => (pairCoordinate j k (J i) (R i) - a) ^ 2)

/-- The alternative statistic centered at the projected sample mean. -/
def empiricalProjectedVariance {ι : Type*} [Fintype ι]
    (J : ι → Fin 3) (R : ι → ℝ) (j k : Fin 3) : ℝ :=
  empiricalProjectedScore J R j k (empiricalProjectionMean J R j k)

def pairScore (Sj Sk Mj Mk a : ℝ) : ℝ :=
  Sj + Sk - 2 * a * (Mj - Mk) + a ^ 2

def bestRayZeroScore (S0 S1 S2 M0 M1 M2 a : ℝ) : ℝ :=
  S0 - 2 * a * M0 + a ^ 2 + max (S1 + 2 * a * M1) (S2 + 2 * a * M2)

def bestOriginScore (S0 S1 S2 : ℝ) : ℝ :=
  max (S0 + S1) (max (S0 + S2) (S1 + S2))

def populationPairScore (T u a : ℝ) : ℝ :=
  pairScore (conMoment T u 2) (disMoment u 2)
    (conMoment T u 1) (disMoment u 1) a

def conditionalConcordantMean (T u : ℝ) : ℝ :=
  conMoment T u 1 / conMoment T u 0

def criticalOriginValue (T : ℝ) : ℝ := T ^ 2 + 3 / 2

def criticalMajorityValue (T : ℝ) : ℝ := T ^ 2 + T + 7 / 4

/-- Covariance of the raywise squared-radius observations. Distinct-ray
products vanish; on a diagonal the product is the fourth moment. -/
def secondMomentCovariance (T u : ℝ) (j k : Fin 3) : ℝ :=
  (if j = k then mscMoment T u j 4 else 0) -
    mscMoment T u j 2 * mscMoment T u k 2

def covarianceForm (Σ : Fin 3 → Fin 3 → ℝ) (v w : Fin 3 → ℝ) : ℝ :=
  ∑ j, ∑ k, v j * Σ j k * w k
end Defs

section SamplingDefs
/-- The literal centered, square-root-normalized vector sum. -/
def normalizedSum {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : ℕ → Ω → E) (m : E) (n : ℕ) (ω : Ω) : E :=
  (Real.sqrt (n : ℝ))⁻¹ • ((∑ k ∈ Finset.range n, X k ω) - (n : ℝ) • m)

/-- A two-atom statistic driven by a measurable majority event. -/
def binaryScore {Ω : Type*} (A : Set Ω) (v0 v1 : ℝ) : Ω → ℝ := by
  classical
  exact fun ω => if ω ∈ A then v1 else v0

/-- The correct centered bootstrap increment at a nonzero observed contrast. -/
def shiftedFold (sign a b a' b' : ℝ) : ℝ :=
  a' + sign * (|b + b'| - |b|)
end SamplingDefs

section Algebra
/-! Exact empirical, threshold, and covariance algebra.

Tripod geometry and probabilistic limit theorems are stated separately in the
manuscript. The elementary deterministic two-ray optimizer is also related to
the existing nye2017.5 package (PR #373); the new use here is its application to
the coalescent law and the original random consensus anchor. No compilation or
kernel verification is asserted for this source draft. -/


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
end Algebra

section Model
/-- The coalescent parameter relation supplies the exact exponential bounds. -/
theorem coalescent_exp_bounds (T : ℝ) (hT : 0 ≤ T) :
    0 < Real.exp (-T) ∧ Real.exp (-T) ≤ 1 := by
  constructor
  · exact Real.exp_pos _
  · exact (Real.exp_le_one_iff).2 (by linarith)

theorem critical_exponential : Real.exp (-Real.log (4 / 3 : ℝ)) = 3 / 4 := by
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4 / 3)]
  norm_num

/-- The familiar majority threshold is instantiated in the actual exponential MSC
parameter, rather than being treated as an independent symbolic input. -/
theorem coalescent_majority_threshold (T : ℝ) :
    (1 / 2 : ℝ) < conMoment T (Real.exp (-T)) 0 ↔ Real.log (4 / 3 : ℝ) < T := by
  rw [majority_threshold, ← critical_exponential, Real.exp_lt_exp]
  constructor <;> intro h <;> linarith

theorem coalescent_concordant_preference (T : ℝ) (hT : 0 < T) :
    disMoment (Real.exp (-T)) 2 < conMoment T (Real.exp (-T)) 2 := by
  exact concordant_second_strict T (Real.exp (-T)) hT (coalescent_exp_bounds T hT.le).2

theorem actual_critical_jump_positive :
    criticalOriginValue (Real.log (4 / 3 : ℝ)) <
      criticalMajorityValue (Real.log (4 / 3 : ℝ)) := by
  exact critical_score_jump_positive _ (Real.log_pos (by norm_num : (1 : ℝ) < 4 / 3)).le
end Model

section Sampling
open MeasureTheory ProbabilityTheory Filter
open scoped Topology RealInnerProductSpace

/-- Cramér--Wold plus Mathlib's actual scalar iid central limit theorem. The proposed
limit is specified by its Gaussian scalar projection laws and matching variances;
no vector CLT or final sampling limit is assumed. -/
theorem iid_vector_clt {E Ω Ω' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (X : ℕ → Ω → E) (m : E) (Y : Ω' → E)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hY : AEMeasurable Y P')
    (hL2 : ∀ t : E, MemLp (fun ω => ⟪X 0 ω, t⟫_ℝ) 2 P)
    (hmean : ∀ t : E, (∫ ω, ⟪X 0 ω, t⟫_ℝ ∂P) = ⟪m, t⟫_ℝ)
    (hgauss : ∀ t : E, HasLaw (fun ω => ⟪Y ω, t⟫_ℝ)
      (gaussianReal 0 (Var[fun ω => ⟪X 0 ω, t⟫_ℝ; P]).toNNReal) P') :
    TendstoInDistribution (normalizedSum X m) atTop Y (fun _ => P) P' := by
  have hXm (i : ℕ) : AEMeasurable (X i) P := (hident i).aemeasurable_fst
  apply TendstoInDistribution.of_inner hY (fun n => by
    unfold normalizedSum
    fun_prop)
  intro t
  have hi : iIndepFun (fun i ω => ⟪X i ω, t⟫_ℝ) P :=
    hindep.comp (fun _ x => ⟪x, t⟫_ℝ) (fun _ => by fun_prop)
  have he : ∀ i, IdentDistrib (fun ω => ⟪X i ω, t⟫_ℝ)
      (fun ω => ⟪X 0 ω, t⟫_ℝ) P P := by
    intro i
    exact (hident i).comp (by fun_prop)
  have h := tendstoInDistribution_inv_sqrt_mul_sum_sub (hgauss t) (hL2 t) hi he
  simpa only [normalizedSum, real_inner_smul_left, inner_sub_left, sum_inner, hmean t] using h

/-- The actual folded weak limit follows from the vector CLT and continuous mapping. -/
theorem iid_folded_clt {E Ω Ω' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (X : ℕ → Ω → E) (m : E) (Y : Ω' → E) (A B : E →L[ℝ] ℝ) (sign : ℝ)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hY : AEMeasurable Y P')
    (hL2 : ∀ t : E, MemLp (fun ω => ⟪X 0 ω, t⟫_ℝ) 2 P)
    (hmean : ∀ t : E, (∫ ω, ⟪X 0 ω, t⟫_ℝ ∂P) = ⟪m, t⟫_ℝ)
    (hgauss : ∀ t : E, HasLaw (fun ω => ⟪Y ω, t⟫_ℝ)
      (gaussianReal 0 (Var[fun ω => ⟪X 0 ω, t⟫_ℝ; P]).toNNReal) P') :
    TendstoInDistribution
      (fun n ω => A (normalizedSum X m n ω) + sign * |B (normalizedSum X m n ω)|)
      atTop (fun ω => A (Y ω) + sign * |B (Y ω)|) (fun _ => P) P' := by
  exact (iid_vector_clt P P' X m Y hindep hident hY hL2 hmean hgauss).continuous_comp
    (g := fun z => A z + sign * |B z|) (by fun_prop)

/-- The star model uses a three-way minimum rather than a two-way folded contrast.
This joint weak limit is derived from the actual iid vector CLT. -/
theorem iid_threeway_clt {E Ω Ω' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (X : ℕ → Ω → E) (m : E) (Y : Ω' → E) (A B C : E →L[ℝ] ℝ)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hY : AEMeasurable Y P')
    (hL2 : ∀ t : E, MemLp (fun ω => ⟪X 0 ω, t⟫_ℝ) 2 P)
    (hmean : ∀ t : E, (∫ ω, ⟪X 0 ω, t⟫_ℝ ∂P) = ⟪m, t⟫_ℝ)
    (hgauss : ∀ t : E, HasLaw (fun ω => ⟪Y ω, t⟫_ℝ)
      (gaussianReal 0 (Var[fun ω => ⟪X 0 ω, t⟫_ℝ; P]).toNNReal) P') :
    TendstoInDistribution (fun n ω =>
      (min (A (normalizedSum X m n ω))
          (min (B (normalizedSum X m n ω)) (C (normalizedSum X m n ω))),
       A (normalizedSum X m n ω) + B (normalizedSum X m n ω) + C (normalizedSum X m n ω) -
         min (A (normalizedSum X m n ω))
           (min (B (normalizedSum X m n ω)) (C (normalizedSum X m n ω)))))
      atTop (fun ω =>
        (min (A (Y ω)) (min (B (Y ω)) (C (Y ω))),
         A (Y ω) + B (Y ω) + C (Y ω) - min (A (Y ω)) (min (B (Y ω)) (C (Y ω)))))
      (fun _ => P) P' := by
  exact (iid_vector_clt P P' X m Y hindep hident hY hL2 hmean hgauss).continuous_comp
    (g := fun z => (min (A z) (min (B z) (C z)),
      A z + B z + C z - min (A z) (min (B z) (C z)))) (by fun_prop)

/-- Expansions with o_P(1) remainders transport their genuine weak limits. This is the
interface for the explicitly derived ratio-anchor and recentering remainders. -/
theorem sampling_limit_with_remainder {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (X V : ℕ → Ω → ℝ) (Y : Ω' → ℝ)
    (hlimit : TendstoInDistribution X atTop Y (fun _ => P) P')
    (hrem : TendstoInMeasure P (V - X) atTop 0)
    (hmeas : ∀ n, AEMeasurable (V n) P) :
    TendstoInDistribution V atTop Y (fun _ => P) P' := by
  exact tendstoInDistribution_of_tendstoInMeasure_sub V Y hlimit hrem hmeas

/-- Evaluating a two-atom random variable is an exact measure identity. -/
theorem binary_score_integral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : Set Ω) (hA : MeasurableSet A)
    (v0 v1 : ℝ) (f : ℝ → ℝ) :
    (∫ ω, f (binaryScore A v0 v1 ω) ∂P) =
      (1 - P.real A) * f v0 + P.real A * f v1 := by
  classical
  have hf : (fun ω => f (binaryScore A v0 v1 ω)) =
      A.piecewise (fun _ => f v1) (fun _ => f v0) := by
    ext ω
    by_cases h : ω ∈ A <;> simp [binaryScore, Set.piecewise, h]
  rw [hf, integral_piecewise hA (integrable_const _).integrableOn
      (integrable_const _).integrableOn]
  simp only [setIntegral_const, smul_eq_mul, measureReal_compl hA, probReal_univ]
  ring

/-- A convergent majority probability produces the actual two-atom weak limit.
The limit's event can live on a different probability space. -/
theorem binary_score_weak_limit {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (A : ℕ → Set Ω) (A' : Set Ω') (v0 v1 : ℝ)
    (hA : ∀ n, MeasurableSet (A n)) (hA' : MeasurableSet A')
    (hprob : Tendsto (fun n => P.real (A n)) atTop (𝓝 (P'.real A'))) :
    TendstoInDistribution (fun n => binaryScore (A n) v0 v1) atTop
      (binaryScore A' v0 v1) (fun _ => P) P' := by
  classical
  have hm (n : ℕ) : AEMeasurable (binaryScore (A n) v0 v1) P := by
    unfold binaryScore
    exact (measurable_const.piecewise (hA n) measurable_const).aemeasurable
  have hm' : AEMeasurable (binaryScore A' v0 v1) P' := by
    unfold binaryScore
    exact (measurable_const.piecewise hA' measurable_const).aemeasurable
  apply (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hm hm').2
  intro f
  have hn (n : ℕ) := binary_score_integral P (A n) (hA n) v0 v1 f
  have hz := binary_score_integral P' A' hA' v0 v1 f
  simpa only [hn, hz] using
    ((tendsto_const_nhds.sub hprob).mul_const (f v0)).add (hprob.mul_const (f v1))

/-- Two-atom transport for the observed score, with the actual weak law and an
explicit almost-sure two-state approximation. -/
theorem score_two_atom_limit {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (A : ℕ → Set Ω) (A' : Set Ω') (v0 v1 : ℝ) (V : ℕ → Ω → ℝ)
    (hA : ∀ n, MeasurableSet (A n)) (hA' : MeasurableSet A')
    (hprob : Tendsto (fun n => P.real (A n)) atTop (𝓝 (P'.real A')))
    (hmeas : ∀ n, AEMeasurable (V n) P)
    (happrox : ∀ᵐ ω ∂P, Tendsto
      (fun n => V n ω - binaryScore (A n) v0 v1 ω) atTop (𝓝 0)) :
    TendstoInDistribution V atTop (binaryScore A' v0 v1) (fun _ => P) P' := by
  classical
  have hm (n : ℕ) : AEMeasurable (binaryScore (A n) v0 v1) P := by
    unfold binaryScore
    exact (measurable_const.piecewise (hA n) measurable_const).aemeasurable
  apply sampling_limit_with_remainder P P' (fun n => binaryScore (A n) v0 v1)
    V (binaryScore A' v0 v1) (binary_score_weak_limit P P' A A' v0 v1 hA hA' hprob)
  · apply tendstoInMeasure_of_tendsto_ae (fun n => ((hmeas n).sub (hm n)).aestronglyMeasurable)
    exact happrox
  · exact hmeas

/-- A positive mixing weight and two distinct atoms give positive actual quadratic
variation about the mean, hence a nondegenerate limiting distribution. -/
theorem binary_score_variation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : Set Ω) (hA : MeasurableSet A)
    (v0 v1 : ℝ) :
    (∫ ω, (binaryScore A v0 v1 ω - ((1 - P.real A) * v0 + P.real A * v1)) ^ 2 ∂P) =
      P.real A * (1 - P.real A) * (v1 - v0) ^ 2 := by
  rw [binary_score_integral P A hA v0 v1]
  ring

/-- The limiting two-atom quadratic variation is strictly positive. -/
theorem binary_score_variation_pos {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : Set Ω) (hA : MeasurableSet A)
    (v0 v1 : ℝ) (hp0 : 0 < P.real A) (hp1 : P.real A < 1) (hv : v0 ≠ v1) :
    0 < ∫ ω, (binaryScore A v0 v1 ω - ((1 - P.real A) * v0 + P.real A * v1)) ^ 2 ∂P := by
  rw [binary_score_variation P A hA v0 v1]
  apply mul_pos (mul_pos hp0 (sub_pos.mpr hp1))
  exact sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hv))

/-- The probability-integral transform is a direct CDF identity. A continuous strictly
increasing normal CDF satisfies these primitive hypotheses. -/
theorem probability_integral_transform {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : Ω → ℝ) (F : ℝ → ℝ) (hstrict : StrictMono F)
    (honto : ∀ t : ℝ, 0 < t → t < 1 → ∃ x, F x = t)
    (hcdf : ∀ x : ℝ, P.real {ω | Z ω ≤ x} = F x)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    P.real {ω | F (Z ω) ≤ t} = t := by
  obtain ⟨x, hx⟩ := honto t ht0 ht1
  have hs : {ω | F (Z ω) ≤ t} = {ω | Z ω ≤ x} := by
    ext ω
    rw [← hx]
    exact hstrict.le_iff_le
  rw [hs, hcdf, hx]

/-- Conditional selection probabilities that are asymptotic to a continuous CDF
of a Gaussian contrast inherit the probability-integral-transform weak law. -/
theorem bootstrap_probability_limit {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (Z q : ℕ → Ω → ℝ) (Z' : Ω' → ℝ) (F : ℝ → ℝ) (hF : Continuous F)
    (hZ : TendstoInDistribution Z atTop Z' (fun _ => P) P')
    (hrem : TendstoInMeasure P (fun n ω => q n ω - F (Z n ω)) atTop 0)
    (hmeas : ∀ n, AEMeasurable (q n) P) :
    TendstoInDistribution q atTop (fun ω => F (Z' ω)) (fun _ => P) P' := by
  exact sampling_limit_with_remainder P P' (fun n ω => F (Z n ω)) q
    (fun ω => F (Z' ω)) (hZ.continuous_comp hF) hrem hmeas

/-- Ordinary resampling subtracts the observed folded contrast, whereas resampling
from an exactly symmetrized law has zero population contrast. -/
theorem shifted_fold_identity (sign a b a' b' : ℝ) :
    (a + a' + sign * |b + b'|) - (a + sign * |b|) =
      shiftedFold sign a b a' b' := by
  unfold shiftedFold
  ring

theorem symmetrized_fold_identity (sign a a' b' : ℝ) :
    shiftedFold sign a 0 a' b' = a' + sign * |b'| := by
  simp [shiftedFold]

/-- The folded increment depends nontrivially on the observed contrast. This is the
explicit nonsmooth algebra behind the cited general bootstrap failure theorem. -/
theorem shifted_fold_not_constant :
    shiftedFold 1 0 0 0 (-1) ≠ shiftedFold 1 0 1 0 (-1) := by
  norm_num [shiftedFold]
end Sampling

end CoalescentPCAChallenge
