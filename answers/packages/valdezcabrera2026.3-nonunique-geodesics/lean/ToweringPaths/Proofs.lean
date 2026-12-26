module

public import ToweringPaths.Defs
import all ToweringPaths.Defs

public section

open scoped BigOperators
open ToweringPaths

namespace ToweringPathsChallenge

private theorem radial_eq_norm {I : Type*} [Fintype I] (f : I → ℝ) :
    radialNorm f = ‖(WithLp.toLp 2 f : EuclideanSpace ℝ I)‖ := by
  rw [EuclideanSpace.norm_eq, radialNorm]
  simp

/-- Independent groups can be merged by Euclidean norms without increasing length. -/
theorem radial_restriction_contraction {J I : Type*} [Fintype J] [Fintype I]
    (x y : J → I → ℝ) (p q : ℝ) :
    (∑ j : J, (radialNorm (x j) - radialNorm (y j))^2) + (p - q)^2 ≤
      (∑ j : J, ∑ i : I, (x j i - y j i)^2) + (p - q)^2 := by
  refine add_le_add ?_ le_rfl
  apply Finset.sum_le_sum
  intro j _
  let X : EuclideanSpace ℝ I := WithLp.toLp 2 (x j)
  let Y : EuclideanSpace ℝ I := WithLp.toLp 2 (y j)
  have hi : (‖X‖ - ‖Y‖)^2 ≤ ‖X - Y‖ ^ 2 :=
    sq_le_sq.mpr ((abs_norm_sub_norm_le X Y).trans (le_abs_self _))
  rw [EuclideanSpace.real_norm_sq_eq] at hi
  simpa [X, Y, radial_eq_norm] using hi

/-- Reaching the zero set of a 1-Lipschitz pendant coordinate costs that length. -/
theorem pendant_zero_lower_bound {X : Type*} [PseudoMetricSpace X]
    (pendant : X → ℝ) (hLip : LipschitzWith 1 pendant) (origin zero : X)
    (hZero : pendant zero = 0) :
    pendant origin ≤ dist origin zero := by
  have h := hLip.dist_le_mul origin zero
  simp only [Real.dist_eq, hZero, sub_zero, NNReal.coe_one, one_mul] at h
  exact (le_abs_self _).trans h

/-- Squared lengths of the two constructed segments under normalized time. -/
theorem saturating_segments (a b c commonSquared : ℝ)
    (ha : 0 < a) (hb : 0 < b) (_hc : 0 < c) (_hCommon : 0 ≤ commonSquared) :
    a^2 + (junctionTime a b)^2 * (c^2 + commonSquared) =
      (junctionTime a b)^2 * squaredCandidate a b c commonSquared ∧
    b^2 + (1 - junctionTime a b)^2 * (c^2 + commonSquared) =
      (1 - junctionTime a b)^2 * squaredCandidate a b c commonSquared := by
  have nonzero : a + b ≠ 0 := (add_pos ha hb).ne'
  unfold junctionTime squaredCandidate
  constructor <;> field_simp [nonzero] <;> ring

/-- Separate distinct positive sprout directions at a positive internal radius. -/
theorem interior_directions_distinct (radius : ℝ) (hRadius : 0 < radius)
    (u v : ℝ × ℝ) (hDirections : u ≠ v) :
    liftedPair radius u ≠ liftedPair radius v := by
  intro eq
  apply hDirections
  apply Prod.ext
  · exact mul_left_cancel₀ hRadius.ne' (congrArg Prod.fst eq)
  · exact mul_left_cancel₀ hRadius.ne' (congrArg Prod.snd eq)

end ToweringPathsChallenge
