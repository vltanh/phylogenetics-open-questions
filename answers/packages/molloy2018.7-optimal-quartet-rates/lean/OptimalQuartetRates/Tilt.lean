module

public import OptimalQuartetRates.Defs

@[expose] public noncomputable section
namespace OptimalQuartetRates
open Filter Real

theorem tilt_limit (ρ c : ℝ) (hp : 0 < ρ) (loss : ℕ → ℝ)
    (bounds : ∀ m : ℕ, 0 < m →
      ρ^m * exp (-c * Real.sqrt m) / 4 ≤ loss m ∧ loss m ≤ 2*ρ^m) :
    Tendsto (fun m : ℕ => -log (loss m)/(m : ℝ)) atTop (nhds (-log ρ)) := by
  have nat : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have low : Tendsto (fun m : ℕ => -log ρ - log 2 / (m : ℝ)) atTop (nhds (-log ρ)) := by
    simpa using (tendsto_const_nhds (x := -log ρ)).sub (tendsto_const_nhds (x := log 2) |>.div_atTop nat)
  have high : Tendsto (fun m : ℕ => -log ρ + c / Real.sqrt m + log 4 / (m : ℝ)) atTop
      (nhds (-log ρ)) := by
    simpa using ((tendsto_const_nhds (x := -log ρ)).add
      ((tendsto_const_nhds (x := c)).div_atTop (Real.tendsto_sqrt_atTop.comp nat))).add
      ((tendsto_const_nhds (x := log 4)).div_atTop nat)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  · filter_upwards [eventually_gt_atTop 0] with m hm
    obtain ⟨lb, ub⟩ := bounds m hm
    have h := Real.log_le_log (lt_of_lt_of_le (by positivity) lb) ub
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have h := Real.log_le_log (by positivity) (bounds m hm).1
    rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_pow] at h
    have eq : c / Real.sqrt m = c * Real.sqrt m / (m : ℝ) := by
      field_simp
      rw [Real.sq_sqrt (by positivity)]
    rw [eq]
    field_simp
    linarith

end OptimalQuartetRates
