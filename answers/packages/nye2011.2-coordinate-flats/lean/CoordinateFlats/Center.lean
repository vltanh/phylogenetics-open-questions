import CoordinateFlats.Defs

noncomputable section
namespace CoordinateFlats

/-- Expanding actual spider squared distances gives this exact quadratic. -/
theorem center_cost_expand (Q W A total z : ℝ) :
    Q + W*z^2 + 2*z*(total-2*A) = centerCost Q W (2*A-total) z := by
  unfold centerCost
  ring

/-- Completing the square is the reason that the spine center is explicit. -/
theorem center_cost_square (Q W b z : ℝ) (hW : W ≠ 0) :
    centerCost Q W b z = centerBaseline Q W b + W*(z-b/W)^2 := by
  unfold centerCost centerBaseline
  field_simp
  ring

/-- If the folded first moment is nonpositive the spine is best. -/
theorem center_cost_nonpos (Q W b z : ℝ)
    (hW : 0 ≤ W) (hz : 0 ≤ z) (hb : b ≤ 0) :
    Q ≤ centerCost Q W b z := by
  unfold centerCost
  have h1 : 0 ≤ W*z^2 := mul_nonneg hW (sq_nonneg _)
  have h2 : 0 ≤ (-2*b)*z := mul_nonneg (by linarith) hz
  nlinarith

/-- At a positive folded moment, its radial center minimizes the quadratic. -/
theorem center_cost_pos (Q W b z : ℝ) (hW : 0 < W) :
    centerBaseline Q W b ≤ centerCost Q W b z := by
  rw [center_cost_square Q W b z (ne_of_gt hW)]
  exact le_add_of_nonneg_right (mul_nonneg hW.le (sq_nonneg _))

/-- At most one ray can have a positive folded first moment. -/
theorem positive_center_ray_unique (Ai Aj total : ℝ)
    (hA : Ai+Aj ≤ total) (hi : 0 < 2*Ai-total) :
    2*Aj-total ≤ 0 := by
  linarith

/-- A strictly nonsticky winning ray separates every other folded moment. -/
theorem other_center_ray_negative (Ai Aj total : ℝ)
    (hA : Ai+Aj ≤ total) :
    2*Aj-total ≤ -(2*Ai-total) := by
  linarith

/-- The center baseline is a quadratic minimum, including zero-radius ties. -/
theorem nonnegative_center_saving (Q W d : ℝ) (hW : 0 < W) :
    centerBaseline Q W d ≤ Q := by
  unfold centerBaseline
  have h : 0 ≤ d^2/W := div_nonneg (sq_nonneg _) hW.le
  linarith

end CoordinateFlats
