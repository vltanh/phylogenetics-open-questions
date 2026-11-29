import FixedK80.HKYModel

set_option autoImplicit false
noncomputable section
open FixedK80 MeasureTheory

namespace FixedHKY

theorem matrix_score_negative (P : Parameters) {B C D s : ℝ}
    (hs : 0 < s) (hB : slow s < B) (hC : B^P.aR ≤ C) (hD : B^P.aY ≤ D) :
    matrixScore P B C D s < 0 := by
  rw [matrix_score_eq_direct, direct_score_eq_channels P hs
    (le_of_lt (lt_trans (Real.exp_pos _) hB))]
  exact channel_score_negative P hs hB hC hD

lemma slow_lt_of_log_bound {B s : ℝ} (hB : 0 < B) (hs : -Real.log B < s) :
    slow s < B := by
  calc
    slow s < Real.exp (Real.log B) := Real.exp_lt_exp.mpr (by linarith)
    _ = B := Real.exp_log hB

/-- A deterministic certificate for every positive local optimum of the stationary
TN93 pair likelihood whose spectral coordinates satisfy the two power inequalities. -/
theorem spectral_local_max_bound (P : Parameters) {B C D s : ℝ}
    (hB : 0 < B) (hC : B^P.aR ≤ C) (hD : B^P.aY ≤ D) (hs : 0 < s)
    (hmax : IsLocalMax (pairLikelihood P B C D) s) : s ≤ -Real.log B := by
  by_contra hn
  have hb := slow_lt_of_log_bound hB (lt_of_not_ge hn)
  have hneg := matrix_score_negative P hs hb hC hD
  have hzero := hmax.hasDerivAt_eq_zero (pair_likelihood_hasDerivAt P B C D hs)
  linarith

theorem spectral_global_max_bound (P : Parameters) {B C D s : ℝ}
    (hB : 0 < B) (hC : B^P.aR ≤ C) (hD : B^P.aY ≤ D) (hs : 0 < s)
    (hmax : ∀ u, 0 < u → pairLikelihood P B C D u ≤ pairLikelihood P B C D s) :
    s ≤ -Real.log B := by
  apply spectral_local_max_bound P hB hC hD hs
  filter_upwards [Ioi_mem_nhds hs] with u hu
  exact hmax u hu

lemma probability_laplace_positive {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (M : ProbabilityRateLaw Ω μ) {a t : ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ t) : 0 < probabilityLaplace M a t :=
  lt_of_lt_of_le (Real.exp_pos _) (probability_laplace_lower M ha ht)

lemma probability_laplace_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (M : ProbabilityRateLaw Ω μ) {a t : ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ t) : probabilityLaplace M a t ≤ 1 := by
  have hpoint : ∀ᵐ ω ∂μ, Real.exp (-a*t*M.rate ω) ≤ 1 := by
    filter_upwards [M.nonneg] with ω hω
    apply Real.exp_le_one_iff.mpr
    have h := mul_nonneg (mul_nonneg ha ht) hω
    nlinarith
  have h := integral_mono_ae (probability_laplace_integrable M ha ht)
    (integrable_const (1 : ℝ)) hpoint
  simpa only [probabilityLaplace, integral_const, probReal_univ, one_smul] using h

lemma laplace_distance_bounds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (M : ProbabilityRateLaw Ω μ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ -Real.log (probabilityLaplace M 1 t) ∧
      -Real.log (probabilityLaplace M 1 t) ≤ t := by
  have hB := probability_laplace_positive M (a := 1) (by norm_num) ht
  have hB1 := probability_laplace_le_one M (a := 1) (by norm_num) ht
  have hlow := probability_laplace_lower M (a := 1) (by norm_num) ht
  have hlog := Real.log_le_log (Real.exp_pos (-1*t)) hlow
  have hlog1 := Real.log_le_log hB hB1
  rw [Real.log_exp] at hlog
  rw [Real.log_one] at hlog1
  constructor <;> linarith

theorem population_score_negative {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (P : Parameters) (M : ProbabilityRateLaw Ω μ)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s)
    (hfit : -Real.log (probabilityLaplace M 1 t) < s) :
    matrixScore P (probabilityLaplace M 1 t) (probabilityLaplace M P.aR t)
      (probabilityLaplace M P.aY t) s < 0 := by
  apply matrix_score_negative P hs
  · exact slow_lt_of_log_bound
      (probability_laplace_positive M (a := 1) (by norm_num) ht) hfit
  · exact probabilityLaplace_rpow_le M P.aR_ge_one ht
  · exact probabilityLaplace_rpow_le M P.aY_ge_one ht

/-- Arbitrary rate laws, including continuous distributions and invariant sites:
every positive local population optimum obeys a transversion-based upper bound. -/
theorem population_local_max_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (P : Parameters) (M : ProbabilityRateLaw Ω μ)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s)
    (hmax : IsLocalMax (populationLikelihood P M t) s) :
    s ≤ -Real.log (probabilityLaplace M 1 t) ∧
      -Real.log (probabilityLaplace M 1 t) ≤ t := by
  constructor
  · exact spectral_local_max_bound P
      (probability_laplace_positive M (a := 1) (by norm_num) ht)
      (probabilityLaplace_rpow_le M P.aR_ge_one ht)
      (probabilityLaplace_rpow_le M P.aY_ge_one ht) hs hmax
  · exact (laplace_distance_bounds M ht).2

/-- The result makes no existence or uniqueness assumption: it bounds every positive
global maximizer of the actual stationary pair likelihood. -/
theorem population_global_max_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (P : Parameters) (M : ProbabilityRateLaw Ω μ)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s)
    (hmax : ∀ u, 0 < u → populationLikelihood P M t u ≤ populationLikelihood P M t s) :
    s ≤ -Real.log (probabilityLaplace M 1 t) ∧
      -Real.log (probabilityLaplace M 1 t) ≤ t := by
  apply population_local_max_bound P M ht hs
  filter_upwards [Ioi_mem_nhds hs] with u hu
  exact hmax u hu

theorem population_global_max_physical_no_overestimate {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (P : Parameters) (M : ProbabilityRateLaw Ω μ)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s)
    (hmax : ∀ u, 0 < u → populationLikelihood P M t u ≤ populationLikelihood P M t s) :
    expectedSubstitutionRate P*s ≤ expectedSubstitutionRate P*t := by
  obtain ⟨hsB,hBt⟩ := population_global_max_bound P M ht hs hmax
  exact mul_le_mul_of_nonneg_left (le_trans hsB hBt) (expected_substitution_rate_pos P).le

theorem hky_population_global_max_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (M : ProbabilityRateLaw Ω μ) (p x y κ : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (hx : 0 < x) (hx1 : x < 1)
    (hy : 0 < y) (hy1 : y < 1) (hκ : 1 ≤ κ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s)
    (hmax : ∀ u, 0 < u →
      populationLikelihood (ofHKY p x y κ hp hp1 hx hx1 hy hy1 hκ) M t u ≤
      populationLikelihood (ofHKY p x y κ hp hp1 hx hx1 hy hy1 hκ) M t s) :
    s ≤ -Real.log (probabilityLaplace M 1 t) ∧
      -Real.log (probabilityLaplace M 1 t) ≤ t :=
  population_global_max_bound (ofHKY p x y κ hp hp1 hx hx1 hy hy1 hκ) M ht hs hmax

end FixedHKY
