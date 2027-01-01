module

public import ReversibleGamma.Defs

@[expose] public noncomputable section

namespace ReversibleGamma

open Set Real MeasureTheory ProbabilityTheory

/-- Time is in gamma-scaled units: the positive latent rate has shape α and rate 1.  Paper `eq:laplace`. -/
theorem gamma_survival (p α t : ℝ) (ha : 0 < α) (ht : 0 ≤ t) :
    p + (1-p) * (∫ x : ℝ in Ioi 0, gammaPDFReal α 1 x * exp (-(t*x))) = survival p α t := by
  have hu : 0 < 1+t := by linarith
  have h : (∫ x : ℝ in Ioi 0, gammaPDFReal α 1 x * exp (-(t*x))) =
      ∫ x : ℝ in Ioi 0, (1/Gamma α) * (x^(α-1) * exp (-((1+t)*x))) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change 0 < x at hx
    simp only [gammaPDFReal, ite_eq_left hx.le, one_rpow, one_mul]
    rw [show -((1+t)*x) = -x + -(t*x) by ring, Real.exp_add]; ring
  rw [h, integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi ha hu]
  unfold survival
  rw [Real.div_rpow zero_le_one hu.le, Real.one_rpow, Real.rpow_neg hu.le]
  field_simp [(Real.Gamma_pos_of_pos ha).ne', (Real.rpow_pos_of_pos hu α).ne']

theorem sharp_tripod : tripodMoments (31/76) 1 (19/7) = ((1/2, 121/256) : ℝ × ℝ) ∧
    tripodMoments (7/16) 2 1 = ((1/2, 121/256) : ℝ × ℝ) := by
  norm_num [tripodMoments, survival, Real.rpow_neg_one, Real.rpow_neg, Real.rpow_two]

end ReversibleGamma
