module

public import ArbitraryBirth.Defs

public section

open ArbitraryBirth
open scoped BigOperators

namespace ArbitraryBirthChallenge

theorem active_series_summable (rates : Rates) (retained : Prefix) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    Summable (fun j : ℕ => ‖(active rates retained j : ℂ) * z ^ (j + 1)‖) := by
  sorry

theorem birth_series_tail (rates : Rates) (J : ℕ) (z : ℂ) (rho : ℝ)
    (hz : ‖z‖ ≤ rho) (hhi : rho ≤ 1) :
    ‖birthSeries rates none z - birthSeries rates (some J) z‖ ≤ rates.total * rho ^ (J + 1) := by
  sorry

theorem finite_mean_field_bound (rates : Rates) (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hmean : Summable (fun j : ℕ => (j + 1 : ℝ) * rates.birth j)) :
    -realBranch rates u ≤ (∑' j : ℕ, (j + 1 : ℝ) * rates.birth j) * (1 - u) := by
  sorry

theorem marked_law_split (rates : Rates) (retained : Prefix) (t : ℝ) (z : ℂ)
    (hs : Summable (fun k => (markedProbability rates retained .survives t k : ℂ) * z ^ k))
    (hd : Summable (fun k => (markedProbability rates retained .dead t k : ℂ) * z ^ k)) :
    familyFlow rates retained t z =
      markedPGF rates retained .survives t z + markedPGF rates retained .dead t z := by
  sorry

theorem sample_point_norm (rho : ℝ) (M i : ℕ) (hr : 0 ≤ rho) :
    ‖samplePoint rho M i‖ = rho := by
  sorry

theorem fourier_sample_error (rho : ℝ) (M k : ℕ) (hr : 0 < rho) (hM : 0 < M)
    (δ : ℝ) (samples reference : ℕ → ℂ)
    (hs : ∀ i < M, ‖samples i - reference i‖ ≤ δ) :
    ‖fourierCoefficient rho M k samples - fourierCoefficient rho M k reference‖ ≤
      (rho ^ k)⁻¹ * δ := by
  sorry

theorem fourier_alias_tail_bound (c : ℕ → ℝ) (hc : Summable c) (hn : ∀ k, 0 ≤ c k)
    (hmass : ∑' k, c k ≤ 1) (rho : ℝ) (hr : 0 ≤ rho) (hhi : rho ≤ 1)
    (M k : ℕ) (hM : 0 < M) :
    (∑' j : ℕ, c (k + (j + 1) * M) * rho ^ ((j + 1) * M)) ≤ rho ^ M := by
  sorry

theorem fourier_root_filter (M n : ℕ) (hM : 0 < M) :
    (∑ i ∈ Finset.range M, ((Complex.exp (2 * Real.pi * Complex.I / M)) ^ n) ^ i) =
      if M ∣ n then (M : ℂ) else 0 := by
  sorry

theorem coefficient_error_of_alias (c : ℕ → ℝ) (hc : Summable c) (hn : ∀ j, 0 ≤ c j)
    (hmass : ∑' j, c j ≤ 1) (rho : ℝ) (hr : 0 < rho) (hhi : rho ≤ 1)
    (M k : ℕ) (hM : 0 < M) (W δ : ℝ) (samples truncated full : ℕ → ℂ)
    (hprefix : ∀ i < M, ‖truncated i - full i‖ ≤ W)
    (hsample : ∀ i < M, ‖samples i - truncated i‖ ≤ δ)
    (halias : fourierCoefficient rho M k full - (c k : ℂ) =
      ((∑' j : ℕ, c (k + (j + 1) * M) * rho ^ ((j + 1) * M)) : ℝ)) :
    ‖fourierCoefficient rho M k samples - (c k : ℂ)‖ ≤
      rho ^ M + (rho ^ k)⁻¹ * (W + δ) := by
  sorry

end ArbitraryBirthChallenge
