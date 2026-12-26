import ThreeStateFitch.Main
import ThreeStateFitch.Tube
import ThreeStateFitch.ThresholdBounds

/-! Reconstruction below the linear-instability boundary and at equality.
These conclusions concern the actual seven-set stochastic law at every height. -/
namespace ThreeStateFitch
noncomputable section

/-- A rational sufficient condition: theta>=19/25, or conservation q>=21/25.
The explicit 9/20 bound is used only on the certified finite parameter interval. -/
theorem rational_reconstruction {θ : ℝ}
    (hlo : 19/25 ≤ θ) (hhi : θ ≤ 1) :
    ∃ η > 0, ∀ n, 1/3+η ≤ accuracy (treeLaw θ n) := by
  by_cases hinterval : θ ≤ 61/80
  · refine ⟨7/60,by norm_num,?_⟩
    intro n
    have h := parameter_interval_accuracy hlo hinterval n
    linarith
  · obtain ⟨r,w,hs⟩ := equilibriumData_exists
    have hθ : 0 < θ := by linarith
    have hk := (multiplier_rational_bounds hs).1
    have hk0 : 0 < multiplier r w := by linarith
    have ht : 61/80 < θ := lt_of_not_ge hinterval
    have hmul := mul_lt_mul_of_pos_right ht hk0
    have hcritical : 1 < θ*multiplier r w := by nlinarith
    exact three_state_reconstruction hs hθ hhi hcritical

/-- The linear criterion is not necessary: the rational left endpoint lies
strictly below it while retaining an explicit positive all-height advantage. -/
theorem linear_boundary_not_necessary {r w : ℝ} (hs : equilibriumData r w) :
    (19/25:ℝ)*multiplier r w < 1 ∧
      ∀ n, (9/20:ℝ) ≤ accuracy (treeLaw (19/25) n) := by
  constructor
  · have h := (multiplier_rational_bounds hs).2
    nlinarith
  · intro n
    exact parameter_interval_accuracy (by norm_num) (by norm_num) n

/-- All-height reconstruction holds at the old linear critical value. -/
theorem critical_accuracy {r w : ℝ} (hs : equilibriumData r w) (n : ℕ) :
    (9/20:ℝ) ≤ accuracy (treeLaw (1/multiplier r w) n) := by
  have hk := multiplier_rational_bounds hs
  have hk0 : 0 < multiplier r w := by linarith [hk.1]
  have hlo : (19/25:ℝ) ≤ 1/multiplier r w := by
    apply (le_div_iff₀ hk0).mpr
    nlinarith [hk.2]
  have hhi : 1/multiplier r w ≤ (61/80:ℝ) := by
    apply (div_le_iff₀ hk0).mpr
    nlinarith [hk.1]
  exact parameter_interval_accuracy hlo hhi n

end
end ThreeStateFitch
