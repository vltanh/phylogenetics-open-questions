module

public import CriticalIndel.Defs

public section

set_option warningAsError false

open CriticalIndel
open scoped BigOperators

namespace CriticalIndelChallenge

/-- The critical generator annihilates length and sends its square to twice the birth intensity. -/
theorem critical_generator_increments (a n : ℝ) :
    a * n * ((n + 1) - n) + a * n * ((n - 1) - n) = 0 ∧
    a * n * ((n + 1)^2 - n^2) + a * n * ((n - 1)^2 - n^2) = 2 * a * n := by
  sorry

/-- Positive root counts make the critical mean and variance determine the scaled depth. -/
theorem critical_length_inverse (m n h k : ℝ) (positive : 0 < m)
    (sameMoments : criticalMoments m h = criticalMoments n k) :
    m = n ∧ h = k := by
  sorry

/-- For a finite conditional law, the two daughter mean counts equal the
ancestral count. Conditional independence then makes their covariance
equal to the ancestral variance. -/
theorem critical_pair_covariance {I L R : Type*} [Fintype I] [Fintype L] [Fintype R]
    (weights ancestor : I → ℝ) (left : I → L → ℝ) (right : I → R → ℝ)
    (leftSize : L → ℝ) (rightSize : R → ℝ) (m h : ℝ)
    (leftMean : ∀ i, branchMean (left i) leftSize = ancestor i)
    (rightMean : ∀ i, branchMean (right i) rightSize = ancestor i)
    (ancestorMean : branchMean weights ancestor = m)
    (ancestorVariance : (∑ i, weights i * (ancestor i)^2) - m^2 = 2 * m * h) :
    branchCrossMoment weights left right leftSize rightSize -
      branchMean weights (fun i => branchMean (left i) leftSize) *
      branchMean weights (fun i => branchMean (right i) rightSize) = 2 * m * h := by
  sorry

/-- The interior count formula has at most one positive attenuation. -/
theorem unique_positive_attenuation (b c a u v : ℝ)
    (posB : 0 < b) (posA : 0 < a) (posU : 0 < u) (posV : 0 < v)
    (first : b * u^2 + c * u - a = 0) (second : b * v^2 + c * v - a = 0) :
    u = v := by
  sorry

/-- The observable coefficient polynomial determines every root-position coefficient. -/
theorem critical_order_polynomial_injective (m : ℕ) (h : ℝ) (positive : 0 < h) :
    Function.Injective (orderedPolynomial m h) := by
  sorry

end CriticalIndelChallenge
