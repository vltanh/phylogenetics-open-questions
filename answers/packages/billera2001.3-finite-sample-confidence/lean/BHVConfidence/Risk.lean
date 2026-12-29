import BHVConfidence.Basic

set_option autoImplicit false
namespace BHVConfidence

/-- The mean objective on a candidate page is one quadratic in its radius. -/
theorem page_risk_expansion (C W rho v b : ℝ) :
    C + W*rho^2 - 2*rho*v + 2*b*rho =
    C + W*rho^2 - 2*rho*(margin v b) := by
  unfold margin
  ring

/-- A nonpositive margin is minimized at radius zero. -/
theorem page_nonpositive_min (W rho m : ℝ)
    (hW : 0 < W) (hr : 0 ≤ rho) (hm : m ≤ 0) :
    0 ≤ W*rho^2 - 2*rho*m := by
  nlinarith [sq_nonneg rho, mul_nonneg hr (neg_nonneg.mpr hm)]

/-- For a positive margin, the minimizing radius is m/W. -/
theorem page_square_gap (W rho m : ℝ) (hW : 0 < W) :
    (W*rho^2-2*rho*m) -
       (W*(m/W)^2-2*(m/W)*m) = W*(rho-m/W)^2 := by
  field_simp [ne_of_gt hW]
  ring

/-- An active page has positive length. -/
theorem positive_ray_length (W m : ℝ) (hW : 0 < W) (hm : 0 < m) :
    0 < m/W := by
  exact div_pos hm hW

/-- A page containing support energy dominates every alternative page.
This is the elementary uniqueness step from the page-mass inequalities. -/
theorem no_two_positive_from_masses
    (total lp lq up uq : ℝ)
    (hlp : 0 ≤ lp) (hlq : 0 ≤ lq)
    (hu : up ≤ lp) (hv : uq ≤ lq)
    (hsum : lp + lq ≤ total)
    (hp : 0 < up - (total - lp)) :
    uq - (total-lq) < 0 := by
  linarith

end BHVConfidence
