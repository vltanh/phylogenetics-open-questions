import BinaryComplexityZero.Defs

open scoped Topology

set_option autoImplicit false

namespace BinaryComplexityZeroChallenge

open BinaryComplexityZero

open MeasureTheory Filter
open scoped BigOperators

theorem descent_direction (k : ℕ) (θ : ℝ) (μ : Measure ℝ)
    (hμ : symmetricLaw μ) (hθ : 0 < θ ∧ θ ≤ 1) :
    HasDerivWithinAt (fun t => complexity k θ (mix t μ (update k θ μ)))
      (-((k : ℝ) + 1) * ∑' j : ℕ,
        θ^(2*j+2) * (moment (2*j+2) μ - moment (2*j+2) (update k θ μ))^2 /
          ((2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1)))
      (Set.Ici 0) 0 := by
  sorry

theorem two_point_quartic (k : ℕ) (θ : ℝ) (hθ : |θ| ≤ 1) :
    Tendsto (fun a : ℝ => complexity k θ (twoPoint a) / a^4)
      (𝓝[Set.Ioi 0] 0)
      (𝓝 ((((k : ℝ) + 1) / 4) * θ^2 * (1 - (k : ℝ) * θ^2))) := by
  sorry

theorem actual_is_global_minimum (k : ℕ) (hk : 2 ≤ k) (θ : ℝ) (hθ : |θ| ≤ 1)
    (μ : Measure ℝ) (hμ : actualLimit k θ μ) :
    complexity k θ μ = optimalValue k θ ∧
      (∀ ν : Measure ℝ, symmetricLaw ν → complexity k θ μ ≤ complexity k θ ν) ∧
      (θ ≠ 0 → ∀ ν : Measure ℝ, symmetricLaw ν →
        complexity k θ ν = optimalValue k θ → ν = μ) := by
  sorry

theorem binary_zero_set (k : ℕ) (hk : 2 ≤ k) (θ : ℝ) (hθ : |θ| ≤ 1)
    (μ : Measure ℝ) (hμ : actualLimit k θ μ) :
    (complexity k θ μ = 0 ↔ (k : ℝ) * θ^2 ≤ 1) ∧
      (complexity k θ μ < 0 ↔ 1 < (k : ℝ) * θ^2) ∧
      (μ = Measure.dirac 0 ↔ (k : ℝ) * θ^2 ≤ 1) := by
  sorry

theorem optimal_derivative (k : ℕ) (hk : 2 ≤ k) (θ : ℝ) (hθ : 0 < θ ∧ θ < 1)
    (μ : Measure ℝ) (hμ : actualLimit k θ μ) :
    HasDerivAt (optimalValue k)
      (-(((k : ℝ) + 1) / 2) *
        (∫ z : ℝ × ℝ, z.1 * z.2 * Real.log (edgeRatio θ z.1 z.2) ∂(pairLaw μ μ)))
      θ ∧ ContinuousOn (optimalValue k) (Set.Icc 0 1) ∧
      StrictAntiOn (optimalValue k) (Set.Ioo (1 / Real.sqrt (k : ℝ)) 1) := by
  sorry

theorem critical_second_moment_and_cubic (k : ℕ) (hk : 2 ≤ k)
    (θ : ℕ → ℝ) (hθ : ∀ᶠ n in atTop, 0 ≤ θ n ∧ θ n ≤ 1 ∧
      0 < distanceAboveCritical k (θ n))
    (hlim : Tendsto (fun n => distanceAboveCritical k (θ n)) atTop (𝓝 0))
    (μ : ℕ → Measure ℝ) (hμ : ∀ᶠ n in atTop, actualLimit k (θ n) (μ n)) :
    Tendsto (fun n => moment 2 (μ n) / distanceAboveCritical k (θ n))
      atTop (𝓝 ((k : ℝ) / ((k : ℝ) - 1))) ∧
    Tendsto (fun n => complexity k (θ n) (μ n) / (distanceAboveCritical k (θ n))^3)
      atTop (𝓝 (cubicCoefficient k)) := by
  sorry

theorem finite_coordinate_zero_set (k : ℕ) (hk : 2 ≤ k) (r : ℕ)
    (θ : Fin r → ℝ) (hθ : ∀ j, |θ j| ≤ 1)
    (μ : Fin r → Measure ℝ) (hμ : ∀ j, actualLimit k (θ j) (μ j)) :
    ((∑ j : Fin r, complexity k (θ j) (μ j)) = 0 ↔
      ∀ j, (k : ℝ) * (θ j)^2 ≤ 1) := by
  sorry

end BinaryComplexityZeroChallenge
