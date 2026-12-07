module

public import ToweringPaths.Defs

public section

open scoped BigOperators
open ToweringPaths

namespace ToweringPathsChallenge

/-- Independent groups can be merged by Euclidean norms without increasing length. -/
theorem radial_restriction_contraction {J I : Type*} [Fintype J] [Fintype I]
    (x y : J → I → ℝ) (p q : ℝ) :
    (∑ j : J, (radialNorm (x j) - radialNorm (y j))^2) + (p - q)^2 ≤
      (∑ j : J, ∑ i : I, (x j i - y j i)^2) + (p - q)^2 := by
  sorry

/-- Reaching the zero set of a 1-Lipschitz pendant coordinate costs that length. -/
theorem pendant_zero_lower_bound {X : Type*} [PseudoMetricSpace X]
    (pendant : X → ℝ) (hLip : LipschitzWith 1 pendant) (origin zero : X)
    (hZero : pendant zero = 0) :
    pendant origin ≤ dist origin zero := by
  sorry

/-- Squared lengths of the two constructed segments under normalized time. -/
theorem saturating_segments (a b c commonSquared : ℝ)
    (ha : 0 < a) (hb : 0 < b) (_hc : 0 < c) (_hCommon : 0 ≤ commonSquared) :
    a^2 + (junctionTime a b)^2 * (c^2 + commonSquared) =
      (junctionTime a b)^2 * squaredCandidate a b c commonSquared ∧
    b^2 + (1 - junctionTime a b)^2 * (c^2 + commonSquared) =
      (1 - junctionTime a b)^2 * squaredCandidate a b c commonSquared := by
  sorry

/-- Separate distinct positive sprout directions at a positive internal radius. -/
theorem interior_directions_distinct (radius : ℝ) (hRadius : 0 < radius)
    (u v : ℝ × ℝ) (hDirections : u ≠ v) :
    liftedPair radius u ≠ liftedPair radius v := by
  sorry

end ToweringPathsChallenge
