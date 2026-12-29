import PositionalMean.Defs

open PositionalMean
open scoped BigOperators

namespace PositionalMeanChallenge

/-- An average with unit-modulus Fourier weights does not amplify a uniform
bound on the input errors. -/
theorem fourier_average_bound (k : ℕ) (positive : 0 < k) (e : ℝ)
    (x y weight : Fin k → ℂ) (unit : ∀ j, ‖weight j‖ = 1)
    (bounded : ∀ j, ‖x j - y j‖ ≤ e) :
    ‖(∑ j, weight j * x j) / (k : ℂ) -
      (∑ j, weight j * y j) / (k : ℂ)‖ ≤ e := by
  sorry

/-- The coefficient conversion propagates bounded errors by the binomial
row sum for this position. -/
theorem shifted_coefficient_bound (m i : ℕ) (a r e : ℝ)
    (nonnegative : 0 ≤ a) (positive : 0 < r)
    (x y : ℕ → ℂ) (bounded : ∀ j ∈ Finset.Ico i m, ‖x j - y j‖ ≤ e) :
    ‖shiftedCoefficient m i a r x - shiftedCoefficient m i a r y‖ ≤
      amplification m i a r * e := by
  sorry

/-- The sum of the positional row bounds has a geometric-series expression. -/
theorem total_amplification (m : ℕ) (a r : ℝ) (positive : 0 < r) :
    (∑ i ∈ Finset.range m, amplification m i a r) =
      ∑ j ∈ Finset.range m, ((1 + a) / r)^j := by
  sorry

/-- A real estimate within a strict half-unit of a binary symbol
has the correct side of the rounding threshold. -/
theorem binary_threshold (estimate : ℝ) (x : Bool)
    (bounded : |estimate - (if x then 1 else 0)| < 1/2) :
    (1/2 < estimate) ↔ x = true := by
  sorry

end PositionalMeanChallenge
