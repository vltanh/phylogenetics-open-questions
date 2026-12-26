import GaussianSupport.StatementFamilyDefs

noncomputable section
open scoped BigOperators
open GaussianSupport

namespace GaussianSupportChallenge

theorem star_weight_reversal (r u v : ℝ) (hr : 0 < r)
    (hvol : 9 < r ^ 2 ∧ r ^ 2 < 16) (hu : 1/2 < u) (huv : u < v) (hv : v < 1) :
    1 < Real.exp (3/2) ∧ r * u < Real.exp (3/2) * v ∧
    u < Real.exp (3/2) * v ∧
    Real.exp (3/2) * v / (r * u + Real.exp (3/2) * v + u) <
      Real.exp (3/2) / (1 + Real.exp (3/2) + 1) := by
  sorry

theorem pendant_exists : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ a ^ 2 = 1 / 5 := by
  sorry

theorem cfn_bridge (a x : ℝ) (ha : a ^ 2 = 1 / 5) (t : Topology) (p : Pattern) :
    cfnProbability a x t p = probability t x p := by
  sorry

theorem probability_sum (t : Topology) (x : ℝ) :
    ∑ p : Pattern, probability t x p = 1 := by
  sorry

theorem probability_positive (t : Topology) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (p : Pattern) : 0 < probability t x p := by
  sorry

theorem counts_positive (p : Pattern) : 0 < counts p := by
  sorry

theorem counts_sum : ∑ p : Pattern, counts p = 50 := by
  sorry

theorem exact_expected_counts (p : Pattern) :
    probability 0 (1 / 5) p = (counts p : ℝ) / 50 := by
  sorry

theorem positive_common_scale : 0 < commonScale := by
  sorry

theorem likelihood_factor (t : Topology) (x : ℝ) :
    dataLikelihood t x = commonScale * likelihood t x := by
  sorry

theorem weighted_peak_le (r s : ℕ) (u v p q : ℝ)
    (hu : 0 < u) (hv : 0 < v) (hp : 0 < p) (hq : 0 < q)
    (hbalance : (r : ℝ) * (u / p - 1) + (s : ℝ) * (v / q - 1) = 0) :
    u ^ r * v ^ s ≤ p ^ r * q ^ s := by
  sorry

theorem weighted_peak_lt (r s : ℕ) (u v p q : ℝ)
    (hrpos : 0 < r) (hu : 0 < u) (hv : 0 < v) (hp : 0 < p) (hq : 0 < q)
    (hbalance : (r : ℝ) * (u / p - 1) + (s : ℝ) * (v / q - 1) = 0)
    (hne : u ≠ p) : u ^ r * v ^ s < p ^ r * q ^ s := by
  sorry

theorem profile_maxima (t : Topology) :
    mode t ∈ Set.Ioo (0 : ℝ) 1 ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, likelihood t x ≤ peak t) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, likelihood t x = peak t ↔ x = mode t) := by
  sorry

theorem evidence_exact (t : Topology) :
    evidence t = ![mass₀, mass₁, mass₁] t := by
  sorry

theorem same_unique_best (t : Topology) (ht : t ≠ 0) :
    peak t < peak 0 ∧ evidence t < evidence 0 := by
  sorry

theorem profile_support_exact :
    profileSupport 0 = (86812553324672 : ℝ) / 109689345779633 := by
  sorry

theorem posterior_support_exact :
    posteriorSupport 0 =
      (109509891155668802086029 : ℝ) / 141408284919918224959117 := by
  sorry

theorem support_reversal : posteriorSupport 0 < profileSupport 0 := by
  sorry

theorem gap_lower_bound : (17 : ℝ) / 1000 < profileSupport 0 - posteriorSupport 0 := by
  sorry

theorem normalized_mass_reversal : mass₀ / peak₀ < mass₁ / peak₁ := by
  sorry

theorem family_cfn_bridge (a q x : ℝ) (ha : a ^ 2 = q) (t : Topology) (p : Pattern) :
    cfnProbability a x t p = familyProbability t q x p := by
  sorry

theorem family_pendant_exists (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ a ^ 2 = q := by
  sorry

theorem family_probability_sum (t : Topology) (q x : ℝ) :
    ∑ p : Pattern, familyProbability t q x p = 1 := by
  sorry

theorem family_probability_positive (t : Topology) (q x : ℝ)
    (hq₀ : 0 < q) (hq₁ : q < 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) (p : Pattern) :
    0 < familyProbability t q x p := by
  sorry

theorem family_normalization (t : Topology) (q x : ℝ) (hA : familyA q ≠ 0) :
    familyDataLikelihood t q x =
      familyScale q * normalizedFamilyLikelihood t (familyParameter q) x := by
  sorry

theorem family_scale_positive (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    0 < familyScale q := by
  sorry

theorem family_parameter_range (q : ℝ) (hq₀ : (3 : ℝ) / 17 ≤ q) (hq₁ : q < 1) :
    (51 : ℝ) / 100 ≤ familyParameter q ∧ familyParameter q < 1 := by
  sorry

theorem gMass8_integral (v : ℝ) : gMass 8 v = gIntegral coefficients8 v := by
  sorry

theorem gMass4_integral (v : ℝ) : gMass 4 v = gIntegral coefficients4 v := by
  sorry

theorem robust_bernstein_identity (v : ℝ) :
    k8 * gMass 4 v - k4 * gMass 8 v =
      robustBernstein ((100 * v - 51) / 49) / robustDenominator := by
  sorry

theorem robust_coefficient_positive (i : Fin 19) : 0 < robustCoefficient i := by
  sorry

theorem kernel_mass_reversal {v : ℝ} (hv0 : 51 / 100 ≤ v) (hv1 : v ≤ 1) :
    gMass 8 v / k8 < gMass 4 v / k4 := by
  sorry

theorem kernel8_peak {v : ℝ} (hv0 : 51 / 100 ≤ v) (hv1 : v < 1) :
    1 / (9 * v) ∈ Set.Ioo (0 : ℝ) 1 ∧
    gKernel 8 v (1 / (9 * v)) = k8 ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, gKernel 8 v x ≤ k8 := by
  sorry

theorem kernel4_peak {v : ℝ} (hv0 : 51 / 100 ≤ v) (hv1 : v < 1) :
    3 / (7 * v) ∈ Set.Ioo (0 : ℝ) 1 ∧
    gKernel 4 v (3 / (7 * v)) = k4 ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, gKernel 4 v x ≤ k4 := by
  sorry

theorem continuum_same_unique_best (q : ℝ) (hq₀ : (3 : ℝ) / 17 ≤ q) (hq₁ : q < 1) :
    (1 - familyParameter q) ^ 4 * k4 < k8 ∧
    (1 - familyParameter q) ^ 4 * gMass 4 (familyParameter q) <
      gMass 8 (familyParameter q) := by
  sorry

theorem continuum_support_reversal (q : ℝ) (hq₀ : (3 : ℝ) / 17 ≤ q) (hq₁ : q < 1) :
    robustPosterior (familyParameter q) < robustProfile (familyParameter q) := by
  sorry

theorem no_close_B_surrogate (p₀ p₁ m₀ m₁ : ℝ)
    (hp₀ : RelativeApprox peak₀ p₀) (hp₁ : RelativeApprox peak₁ p₁)
    (hm₀ : RelativeApprox mass₀ m₀) (hm₁ : RelativeApprox mass₁ m₁) :
    ¬p₀ * m₁ ≤ m₀ * p₁ := by
  sorry

end GaussianSupportChallenge
