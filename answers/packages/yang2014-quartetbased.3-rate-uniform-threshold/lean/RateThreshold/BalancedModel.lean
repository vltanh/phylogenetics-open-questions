module

public import RateThreshold.Model

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RateThreshold

theorem balanced_true_formula (x z y : ℝ) :
    (∑ a : Base, ∑ b : Base, if a = b then 0 else joint x x z z y a a b b) =
      balancedTrue x z y := by
  norm_num [joint, kernel, balancedTrue, Fin.sum_univ_succ]; ring

theorem balanced_false_formulas (x z y : ℝ) :
    (∑ a : Base, ∑ b : Base, if a = b then 0 else joint x x z z y a b a b) =
      balancedFalse x z y ∧
    (∑ a : Base, ∑ b : Base, if a = b then 0 else joint x x z z y a b b a) =
      balancedFalse x z y := by
  constructor <;>
    norm_num [joint, kernel, balancedFalse, Fin.sum_univ_succ] <;> ring

private theorem balancedLeft (x z y : ℝ) (a b c d : Base) :
    joint x x z z y b a c d = joint x x z z y a b c d := by
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

private theorem balancedFlip (x z y : ℝ) (a b c d : Base) :
    joint x x z z y c d a b = joint z z x x y a b c d := by
  unfold joint
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [kernel_symmetric y v u]
  ring

private theorem balancedOrigin (x z y : ℝ) :
    balancedActualPendant 0 x z y = balancedPendant x z y := by
  norm_num [balancedActualPendant, balancedRelabeledJoint,
    balancedPendant, balancedSame, balancedCross, joint, kernel,
    Fin.sum_univ_succ]
  ring_nf
  simp [min_comm]

private theorem pendantTransfer (i : Fin 4) (x z y u v : ℝ)
    (eq : balancedRelabeledJoint i x z y = balancedRelabeledJoint 0 u v y) :
    balancedActualPendant i x z y = balancedPendant u v y := by
  rw [← balancedOrigin u v y]
  simp only [balancedActualPendant, eq]

theorem balanced_actual_pendant_formula (i : Fin 4) (x z y : ℝ) :
    balancedActualPendant i x z y =
      ![balancedPendant x z y, balancedPendant x z y,
        balancedPendant z x y, balancedPendant z x y] i := by
  fin_cases i
  · exact balancedOrigin x z y
  · apply pendantTransfer 1 x z y x z
    funext a b c d
    exact balancedLeft x z y a b c d
  · apply pendantTransfer 2 x z y z x
    funext a b c d
    exact balancedFlip x z y a b c d
  · apply pendantTransfer 3 x z y z x
    funext a b c d
    exact (balancedFlip x z y b a c d).trans (balancedLeft z x y a b c d)

theorem balanced_actual_mean_formula (x z y : ℝ) :
    balancedActualMean x z y = balancedMean x z y := by
  unfold balancedActualMean
  simp_rw [balanced_actual_pendant_formula]
  norm_num [Fin.sum_univ_succ, balancedMean]; ring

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
