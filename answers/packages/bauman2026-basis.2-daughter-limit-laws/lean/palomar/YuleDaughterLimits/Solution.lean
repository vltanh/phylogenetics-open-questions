import YuleDaughterLimits.Defs

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory

namespace YuleDaughterLimitsChallenge

open YuleDaughterLimits

/-- The leaf-indexed recurrence used for both mean and covariance. -/
theorem solve_transfer (a x : ℕ → ℝ) (ha : a 1 = 0) (hx : x 1 = 0)
    (recurrence : ∀ n ≥ 2,
      x n = a n + 2 * splitAverage n x) :
    ∀ n ≥ 1, x n = transfer a n := by
  sorry

/-- Ordered Yule mass and the finite mean/covariance formulas, Theorem 1. -/
theorem finite_moments (trees : ShapeIndex) (g k : Toll) (n : ℕ) (hn : 1 ≤ n) :
    expectation trees n (fun _ => 1) = 1 ∧
    expectation trees n (Tree.total g) = mean g n ∧
    covariance trees n g k = transfer (rootCovariance g k) n := by
  sorry

/-- The explicit tail and finite-support covariance, Theorem 1. -/
theorem eventual_covariance (trees : ShapeIndex) (a b : ℕ × ℕ)
    (ha : Valid a) (hb : Valid b) (n : ℕ) (hn : size a + size b < n) :
    covariance trees n (daughter a) (daughter b) = n * slope a b := by
  sorry

/-- Nontrivial finite combinations have strictly positive limiting variance. -/
theorem slopes_positive (d : ℕ) (coordinate : Fin d → ℕ × ℕ)
    (hinj : Function.Injective coordinate) (valid : ∀ a, Valid (coordinate a))
    (c : Fin d → ℝ) (nonzero : ∃ a, c a ≠ 0) :
    0 < ∑ a, ∑ b, c a * c b * slope (coordinate a) (coordinate b) := by
  sorry

/-- Direct check on the two possible unordered shapes on four leaves. -/
theorem four_leaves (trees : ShapeIndex) :
    covariance trees 4 (daughter (1, 2)) (daughter (1, 3)) = 2 / 9 := by
  sorry

/-- Uniform centering of a continuous root profile, including the logarithmic case. -/
theorem center_profile (g : Toll) (α : ℝ) (φ : ℝ → ℝ)
    (hα : 1 / 2 ≤ α) (profile : HasProfile g α φ) :
    (∫ u in (0 : ℝ)..1, centeredProfile α φ u) = 0 ∧
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ i ∈ Finset.Ico 1 n,
      |innovation g n i / (n : ℝ) ^ α - centeredProfile α φ (i / (n : ℝ))| < ε := by
  sorry

/-- Joint limit in characteristic-function form, plus convergence of second moments.
The zero off-block Gaussian covariances and product with the cascade
characteristic function encode independence of the three blocks. -/
theorem joint_limits (d : ℕ) (trees : ShapeIndex) (family : Family d) :
    ∃! μ : Measure (Fin d → ℝ),
      IsCascade family μ ∧
      (∀ a b, (∫ x, x a * x b ∂μ) = family.cascadeCovariance a b) ∧
      (∀ t, Filter.Tendsto (fun n => treeCharacteristic trees n family t)
        Filter.atTop
        (nhds (((Real.exp (-(∑ a, ∑ b, t a * t b *
                 family.gaussianCovariance a b) / 2) : ℝ) : ℂ) * characteristic μ t))) ∧
      (∀ a b, Filter.Tendsto
        (fun n => covariance trees n (family.toll a) (family.toll b) /
          (family.normalization a n * family.normalization b n))
        Filter.atTop (nhds (family.gaussianCovariance a b + family.cascadeCovariance a b))) := by
  sorry

end YuleDaughterLimitsChallenge
