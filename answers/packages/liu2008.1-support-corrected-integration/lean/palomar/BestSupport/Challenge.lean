import Mathlib

noncomputable section

open MeasureTheory Finset Filter
open scoped BigOperators Interval

namespace BestSupportChallenge

noncomputable def evidence {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (L : Ω → ℝ) : ℝ := ∫ s, L s ∂μ

noncomputable def supportMass {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (L : Ω → ℝ) : ℝ :=
  ∫ s, if L s = 0 then (0 : ℝ) else 1 ∂μ

noncomputable def reciprocalMoment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (L : Ω → ℝ) : ℝ :=
  ∫ s, (L s / evidence μ L) / L s ∂μ

noncomputable def harmonicTarget {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (L : Ω → ℝ) : ℝ := (reciprocalMoment μ L)⁻¹

noncomputable def harmonicMean (N : ℕ) (values : ℕ → ℝ) : ℝ :=
  ((∑ i ∈ range N, (values i)⁻¹) / (N : ℝ))⁻¹

noncomputable def unnormalizedReciprocalSum (N : ℕ) (values : ℕ → ℝ) : ℝ :=
  (∑ i ∈ range N, (values i)⁻¹)⁻¹

noncomputable def pairDensity (r age t : ℝ) : ℝ :=
  if age ≤ t then r * Real.exp (-r * (t - age)) else 0

noncomputable def coalescentDensity {n : ℕ} (r age : ℝ)
    (times : Fin n → ℝ) : ℝ := ∏ i, pairDensity r age (times i)

noncomputable def twoAtomEvidence {n : ℕ} (p r a b : ℝ)
    (times : Fin n → ℝ) : ℝ :=
  p * coalescentDensity r a times + (1 - p) * coalescentDensity r b times

noncomputable def twoAtomPosterior {n : ℕ} (p r a b : ℝ)
    (times : Fin n → ℝ) (older : Bool) : ℝ :=
  if older then
    (1 - p) * coalescentDensity r b times / twoAtomEvidence p r a b times
  else p * coalescentDensity r a times / twoAtomEvidence p r a b times

noncomputable def powerKernel (K : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  K * x ^ (-(n : ℤ))

noncomputable def cutEvidence (a K : ℝ) (n : ℕ) : ℝ :=
  ∫ x in a..1, powerKernel K n x

noncomputable def cutReciprocalMoment (a K : ℝ) (n : ℕ) : ℝ :=
  ∫ x in a..1, (powerKernel K n x / cutEvidence a K n) / powerKernel K n x

noncomputable def harmonicMass (m : ℕ) : ℝ :=
  ∑ k ∈ range m, 1 / ((k : ℝ) + 1)

noncomputable def geometricDensity (m : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ range m, z ^ k

noncomputable def polynomialMass (m : ℕ) (b : ℝ) : ℝ :=
  ∫ z in 0..b, geometricDensity m z

noncomputable def minimumCDF (m : ℕ) (b : ℝ) : ℝ :=
  polynomialMass m b / harmonicMass m

/-- Integrating out the transformed divergence x from the uncorrected joint density.
Here m + 1 is the number of loci and z is the exponential of minus their minimum age. -/
noncomputable def distortedMinimumDensity (m : ℕ) (z : ℝ) : ℝ :=
  ∫ x in z..1,
    (((m : ℝ) + 1) * z ^ m / (1 - z)) * x ^ (-(m : ℤ) - 1)



theorem reciprocal_moment_support {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (L : Ω → ℝ) (hZ : evidence μ L ≠ 0) :
    reciprocalMoment μ L = supportMass μ L / evidence μ L := by
  sorry

theorem harmonic_target_support {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (L : Ω → ℝ) (hZ : evidence μ L ≠ 0) :
    harmonicTarget μ L = evidence μ L / supportMass μ L := by
  sorry

theorem support_correction {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (L : Ω → ℝ) (hZ : evidence μ L ≠ 0)
    (hC : supportMass μ L ≠ 0) :
    supportMass μ L * harmonicTarget μ L = evidence μ L := by
  sorry

theorem harmonic_exact_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (L : Ω → ℝ) (hZ : evidence μ L ≠ 0)
    (hC : supportMass μ L ≠ 0) :
    harmonicTarget μ L = evidence μ L ↔ supportMass μ L = 1 := by
  sorry

theorem odds_distortion (z₁ z₂ c₁ c₂ : ℝ)
    (hz₂ : z₂ ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    (z₁ / c₁) / (z₂ / c₂) = (z₁ / z₂) * (c₂ / c₁) := by
  sorry

theorem odds_preserved_iff (z₁ z₂ c₁ c₂ : ℝ)
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    (z₁ / c₁) / (z₂ / c₂) = z₁ / z₂ ↔ c₁ = c₂ := by
  sorry

theorem all_odds_preserved_iff {Γ : Type*} [Nonempty Γ] (z c : Γ → ℝ)
    (hz : ∀ g, z g ≠ 0) (hc : ∀ g, c g ≠ 0) :
    (∀ g h, (z g / c g) / (z h / c h) = z g / z h) ↔
      ∃ C : ℝ, ∀ g, c g = C := by
  sorry

theorem unequal_support_reverses_order (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (h : c₁ < c₂) :
    (c₁ + c₂) / 2 < c₂ ∧
      ((c₁ + c₂) / 2) / c₁ > c₂ / c₂ := by
  sorry

theorem harmonic_mean_constant (N : ℕ) (c : ℝ) (hN : 0 < N) (hc : c ≠ 0) :
    harmonicMean N (fun _ => c) = c := by
  sorry

theorem reciprocal_sum_constant (N : ℕ) (c : ℝ) (hN : 0 < N) (hc : c ≠ 0) :
    unnormalizedReciprocalSum N (fun _ => c) = c / N := by
  sorry

theorem pair_density_pos (r age t : ℝ) (hr : 0 < r) (ht : age ≤ t) :
    0 < pairDensity r age t := by
  sorry

theorem coalescent_density_pos {n : ℕ} (r age : ℝ) (times : Fin n → ℝ)
    (hr : 0 < r) (h : ∀ i, age ≤ times i) :
    0 < coalescentDensity r age times := by
  sorry

theorem coalescent_density_zero {n : ℕ} (r age : ℝ) (times : Fin n → ℝ)
    (i : Fin n) (h : times i < age) :
    coalescentDensity r age times = 0 := by
  sorry

theorem two_atom_evidence {n : ℕ} (p r a b : ℝ) (times : Fin n → ℝ)
    (i : Fin n) (h : times i < b) :
    twoAtomEvidence p r a b times = p * coalescentDensity r a times := by
  sorry

theorem two_atom_posterior {n : ℕ} (p r a b : ℝ) (times : Fin n → ℝ)
    (hp : 0 < p) (hr : 0 < r) (ha : ∀ i, a ≤ times i)
    (i : Fin n) (hb : times i < b) :
    twoAtomPosterior p r a b times false = 1 ∧
      twoAtomPosterior p r a b times true = 0 := by
  sorry

theorem arbitrary_stopping_obstruction {n : ℕ} (p r a b : ℝ)
    (times : Fin n → ℝ) (N : ℕ) (hp : 0 < p) (hr : 0 < r)
    (ha : ∀ i, a ≤ times i) (i : Fin n) (hb : times i < b) (hN : 0 < N) :
    harmonicMean N (fun _ => coalescentDensity r a times) /
      twoAtomEvidence p r a b times = p⁻¹ := by
  sorry

theorem arbitrary_error_factor {n : ℕ} (B r a b : ℝ)
    (times : Fin n → ℝ) (N : ℕ) (hB : 1 < B) (hr : 0 < r)
    (ha : ∀ i, a ≤ times i) (i : Fin n) (hb : times i < b) (hN : 0 < N) :
    harmonicMean N (fun _ => coalescentDensity r a times) /
      twoAtomEvidence B⁻¹ r a b times = B := by
  sorry

theorem identical_inner_traces {n : ℕ} (p q r a b : ℝ) (times : Fin n → ℝ)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (ha : ∀ i, a ≤ times i)
    (i : Fin n) (hb : times i < b) (older : Bool) :
    twoAtomPosterior p r a b times older = twoAtomPosterior q r a b times older := by
  sorry

theorem power_kernel_pos (K : ℝ) (n : ℕ) (x : ℝ) (hK : 0 < K) (hx : 0 < x) :
    0 < powerKernel K n x := by
  sorry

theorem cut_evidence_pos (a K : ℝ) (n : ℕ) (ha : 0 < a)
    (ha₁ : a < 1) (hK : 0 < K) :
    0 < cutEvidence a K n := by
  sorry

theorem cut_reciprocal_moment (a K : ℝ) (n : ℕ) (ha : 0 < a)
    (ha₁ : a < 1) (hK : 0 < K) :
    cutReciprocalMoment a K n = (1 - a) / cutEvidence a K n := by
  sorry

theorem continuous_bias_factor (a K : ℝ) (n : ℕ) (ha : 0 < a)
    (ha₁ : a < 1) (hK : 0 < K) :
    (cutReciprocalMoment a K n)⁻¹ / cutEvidence a K n = (1 - a)⁻¹ := by
  sorry

theorem continuous_arbitrary_factor (B K : ℝ) (n : ℕ) (hB : 1 < B) (hK : 0 < K) :
    (cutReciprocalMoment (1 - B⁻¹) K n)⁻¹ /
      cutEvidence (1 - B⁻¹) K n = B := by
  sorry

theorem polynomial_mass_formula (m : ℕ) (b : ℝ) :
    polynomialMass m b = ∑ k ∈ range m, b ^ (k + 1) / ((k : ℝ) + 1) := by
  sorry

theorem polynomial_mass_one (m : ℕ) : polynomialMass m 1 = harmonicMass m := by
  sorry

theorem harmonic_mass_pos (m : ℕ) (hm : 0 < m) : 0 < harmonicMass m := by
  sorry

theorem minimum_cdf_formula (m : ℕ) (b : ℝ) :
    minimumCDF m b =
      (∑ k ∈ range m, b ^ (k + 1) / ((k : ℝ) + 1)) / harmonicMass m := by
  sorry

theorem minimum_cdf_one (m : ℕ) (hm : 0 < m) : minimumCDF m 1 = 1 := by
  sorry

theorem minimum_cdf_nonneg (m : ℕ) (b : ℝ) (hb : 0 ≤ b) :
    0 ≤ minimumCDF m b := by
  sorry

theorem polynomial_mass_bound (m : ℕ) (b : ℝ) (hb : 0 ≤ b) (hb₁ : b < 1) :
    polynomialMass m b ≤ b / (1 - b) := by
  sorry

theorem minimum_cdf_bound (m : ℕ) (b : ℝ) (hm : 0 < m)
    (hb : 0 ≤ b) (hb₁ : b < 1) :
    minimumCDF m b ≤ (b / (1 - b)) / harmonicMass m := by
  sorry

theorem minimum_cdf_tends_zero (b : ℝ) (hb : 0 ≤ b) (hb₁ : b < 1) :
    Filter.Tendsto (fun m : ℕ => minimumCDF m b) Filter.atTop (nhds 0) := by
  sorry

theorem distorted_minimum_polynomial (m : ℕ) (z : ℝ) (hm : 0 < m)
    (hz : 0 < z) (hz₁ : z < 1) :
    distortedMinimumDensity m z = (((m : ℝ) + 1) / m) * geometricDensity m z := by
  sorry

theorem distorted_minimum_normalizer (m : ℕ) (hm : 0 < m) :
    (∫ z in (0 : ℝ)..1, distortedMinimumDensity m z) =
      (((m : ℝ) + 1) / m) * harmonicMass m := by
  sorry

end BestSupportChallenge
