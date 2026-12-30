import Mathlib

/-!
Radial algebra for complete-multipartite components: each component is
modelled by an origin-glued wedge of nonnegative Euclidean orthants.
The BHV metric realization of that wedge is proved in the manuscript and
is not assumed to be available as a completed Mathlib instance here.
Source-reviewed draft, intentionally not compiled.
-/

namespace ConsensusCliques

/-- Cauchy--Schwarz on a candidate page reduces its loss to a radial quadratic.
The dot product bound is explicit: this does not silently assume an inner
product or geometry on a preexisting BHV space. -/
theorem page_energy_lower (W a b r dot C : ℝ)
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hcs : dot ≤ r*a) :
    C + W*r^2-2*dot+2*b*r ≥ C + W*r^2-2*(a-b)*r := by
  linarith

/-- Every page with nonpositive margin is minimized at its origin. -/
theorem page_origin_optimal (W h r : ℝ)
    (hW : 0 < W) (hr : 0 ≤ r) (hh : h ≤ 0) :
    0 ≤ W*r^2-2*h*r := by
  have h1 := mul_nonneg hW.le (sq_nonneg r)
  have h2 := mul_nonneg (neg_nonneg.mpr hh) hr
  nlinarith

/-- For positive margin, the radial objective has the exact square gap. -/
theorem page_radial_exact_gap (W h r : ℝ) (hW : 0 < W) :
    (W*r^2-2*h*r)-(W*(h/W)^2-2*h*(h/W)) =
      W*(r-h/W)^2 := by
  field_simp [ne_of_gt hW]
  ring

/-- Positive margin gives an admissible positive radial minimizer. -/
theorem page_positive_radius (W h : ℝ)
    (hW : 0 < W) (hh : 0 < h) : 0 < h/W := by
  exact div_pos hh hW

/-- The winning page strictly improves on the unresolved component. -/
theorem page_positive_improvement (W h : ℝ)
    (hW : 0 < W) (hh : 0 < h) :
    W*(h/W)^2-2*h*(h/W) < 0 := by
  have ha : 0 < h/W := div_pos hh hW
  have heq : W*(h/W)^2-2*h*(h/W) = -(h^2/W) := by
    field_simp [ne_of_gt hW]
    ring
  rw [heq]
  exact neg_lt_zero.mpr (div_pos (sq_pos_of_pos hh) hW)

/-- Two pages cannot both dominate when normed aggregate length is bounded
by the corresponding sum of sample norms (triangle inequality). -/
theorem two_pages_cannot_win (ai aj Li Lj other : ℝ)
    (hAi : ai ≤ Li) (hAj : aj ≤ Lj) (ho : 0 ≤ other)
    (hi : 0 < ai-(Lj+other))
    (hj : 0 < aj-(Li+other)) : False := by
  linarith

/-- A total page-margin perturbation bounded by the weighted sum of the
individual Euclidean sample perturbations preserves a sufficiently large gap.
The metric triangle inequalities establishing that input are in the paper. -/
theorem page_margin_stable (h h' Δ : ℝ)
    (hd : |h'-h| ≤ Δ) (hgap : Δ < h) : 0 < h' := by
  have h1 := neg_abs_le (h'-h)
  linarith

/-- If all margins remain strictly negative the unresolved origin is stable. -/
theorem page_zero_margin_stable (h h' Δ : ℝ)
    (hd : |h'-h| ≤ Δ) (hgap : h < -Δ) : h' < 0 := by
  have h1 := le_abs_self (h'-h)
  linarith

end ConsensusCliques
