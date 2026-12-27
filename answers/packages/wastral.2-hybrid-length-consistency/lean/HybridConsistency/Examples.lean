module

public import HybridConsistency.Channel

@[expose] public section
namespace HybridConsistency

theorem exp_neg_nat_log_two (n : ℕ) :
    Real.exp (-((n : ℝ) * Real.log 2)) = (1 / 2 : ℝ) ^ n := by
  rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  simp [one_div, inv_pow]

theorem exact_example_parameters :
    mscContrast (Real.log 2) = 1 / 2 ∧
    Real.exp (-(3 * Real.log 2)) = 1 / 8 ∧
    Real.exp (-(5 * Real.log 2)) = 1 / 32 ∧
    Real.exp (-(Real.log 2)) = 1 / 2 ∧
    Real.exp (-(2 * Real.log 2)) = 1 / 4 := by
  have h1 := exp_neg_nat_log_two 1
  have h2 := exp_neg_nat_log_two 2
  have h3 := exp_neg_nat_log_two 3
  have h5 := exp_neg_nat_log_two 5
  norm_num at h1 h2 h3 h5
  norm_num [mscContrast, h1, h2, h3, h5]

theorem strict_rescue_example :
    rescueSupport = ![(1 / 6 : ℝ), 5 / 24, 7 / 72] ∧
    rescueHybrid = ![(19 / 1440 : ℝ), 239 / 25920, 89 / 25920] ∧
    rescueSupport 0 < rescueSupport 1 ∧
    rescueHybrid 1 < rescueHybrid 0 ∧ rescueHybrid 2 < rescueHybrid 0 := by
  norm_num [rescueSupport, rescueHybrid, calibratedScore, mscMasses,
    masses, signalMass, discordantMass, channel, biasVector, Fin.sum_univ_succ,
    funext_iff, Fin.forall_fin_succ]

theorem correlated_rate_reversal :
    correlatedSupport = ![(4 / 9 : ℝ), 7 / 27, 4 / 27] ∧
    correlatedHybrid = ![(37 / 5600 : ℝ), 5009 / 544320, 1313 / 544320] ∧
    correlatedSupport 1 < correlatedSupport 0 ∧
    correlatedSupport 2 < correlatedSupport 0 ∧
    correlatedHybrid 0 < correlatedHybrid 1 ∧
    correlatedHybrid 2 < correlatedHybrid 1 ∧
    correlatedHybrid 0 - correlatedHybrid 1 = -1009 / 388800 := by
  norm_num [correlatedSupport, correlatedHybrid, calibratedScore, mscMasses,
    masses, signalMass, discordantMass, channel, biasVector, Fin.sum_univ_succ,
    funext_iff, Fin.forall_fin_succ]

end HybridConsistency
