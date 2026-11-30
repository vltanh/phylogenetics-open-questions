import RateThreshold.Model

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RateThreshold

theorem balanced_true_formula (x z y : ℝ) :
    (∑ a : Base, ∑ b : Base, if a = b then 0 else joint x x z z y a a b b) =
      balancedTrue x z y := by
  norm_num [joint, kernel, balancedTrue, Fin.sum_univ_succ] <;> ring

theorem balanced_false_formulas (x z y : ℝ) :
    (∑ a : Base, ∑ b : Base, if a = b then 0 else joint x x z z y a b a b) =
      balancedFalse x z y ∧
    (∑ a : Base, ∑ b : Base, if a = b then 0 else joint x x z z y a b b a) =
      balancedFalse x z y := by
  constructor <;>
    norm_num [joint, kernel, balancedFalse, Fin.sum_univ_succ] <;> ring

/-- All twelve literal candidates, with no assumption that a cross candidate minimizes. -/
theorem balanced_actual_pendant_formula (i : Fin 4) (x z y : ℝ) :
    balancedActualPendant i x z y =
      ![balancedPendant x z y, balancedPendant x z y,
        balancedPendant z x y, balancedPendant z x y] i := by
  fin_cases i <;>
    norm_num [balancedActualPendant, balancedRelabeledJoint,
      balancedPendant, balancedSame, balancedCross, joint, kernel,
      Fin.sum_univ_succ] <;>
    ring_nf <;> simp [min_comm]

theorem balanced_actual_mean_formula (x z y : ℝ) :
    balancedActualMean x z y = balancedMean x z y := by
  unfold balancedActualMean
  simp_rw [balanced_actual_pendant_formula]
  norm_num [Fin.sum_univ_succ, balancedMean] <;> ring

theorem balanced_cross_mean_formula (x z y : ℝ) :
    balancedCrossMean x z y =
      3*(3-x^2-z^2-x^2*z^2+4*x*z*y*(1-x*z))/64 := by
  unfold balancedCrossMean balancedCross
  ring

theorem balanced_symmetries (x z y : ℝ) :
    balancedTrue x z y = balancedTrue z x y ∧
    balancedFalse x z y = balancedFalse z x y ∧
    balancedMean x z y = balancedMean z x y := by
  constructor
  · unfold balancedTrue; ring
  constructor
  · unfold balancedFalse; ring
  · unfold balancedMean; ring

theorem balanced_mean_le_cross (x z y : ℝ) :
    balancedMean x z y ≤ balancedCrossMean x z y := by
  have hx := min_le_left (balancedCross x z y) (balancedSame x z y)
  have hz := min_le_left (balancedCross z x y) (balancedSame z x y)
  unfold balancedMean balancedPendant balancedCrossMean
  linarith

theorem balanced_ordered_pendant {x z y : ℝ}
    (hz : 0 ≤ z) (hzx : z ≤ x) (hx : x ≤ 1) (hy : y ≤ 1) :
    balancedPendant z x y = balancedCross z x y := by
  have hzn : 0 ≤ 1-z := by linarith
  have hxn : 0 ≤ x := le_trans hz hzx
  have hyn : 0 ≤ 1-y := sub_nonneg.mpr hy
  have hgap : 0 ≤ x*(z+1)-z*y*(x+1) := by
    have h₁ : 0 ≤ z*(1-y)*(x+1) := by positivity
    nlinarith
  unfold balancedPendant balancedSame
  apply min_eq_left
  have hp : 0 ≤ 3*x*(1-z)*(x*(z+1)-z*y*(x+1))/8 := by positivity
  linarith

end RateThreshold
