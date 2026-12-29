module

public import RareRoute.Reporting

@[expose] public section

namespace RareRoute

theorem triple_survival (t : ℝ) :
    Real.exp (-3*t) + (∫ s in (0:ℝ)..t, Real.exp (-3*s) * Real.exp (-(t-s))) =
      (Real.exp (-t) + Real.exp (-t)^3)/2 := by
  let F (s : ℝ) := - Real.exp (-t - 2*s) / 2
  have der (s : ℝ) : HasDerivAt F (Real.exp (-3*s) * Real.exp (-(t-s))) s := by
    have h := (((hasDerivAt_const s (-t)).sub
      ((hasDerivAt_id' s).const_mul (2:ℝ))).exp.neg).div_const 2
    unfold F
    convert h using 1
    simp only [Pi.sub_apply]
    rw [← Real.exp_add, show -3*s+ -(t-s) = -t - 2*s by ring]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=F) (fun s _ => der s)
    (by exact Continuous.intervalIntegrable (by fun_prop) _ _)]
  have ht : Real.exp (-t)^3 = Real.exp (-3*t) := by
    rw [← Real.exp_natCast_mul]
    norm_num
  unfold F
  rw [ht,show -t-2*t = -3*t by ring]
  simp
  ring

theorem triple_half :
    Real.exp (-3*Real.log 2) +
      (∫ s in (0:ℝ)..Real.log 2, Real.exp (-3*s) * Real.exp (-(Real.log 2-s))) =
      5/16 := by
  rw [triple_survival, Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  norm_num

end RareRoute
