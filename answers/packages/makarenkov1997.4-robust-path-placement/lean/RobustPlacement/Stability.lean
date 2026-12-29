module
public import RobustPlacement.Coordinates
public section
namespace RobustPlacement

/-- Result 4. Endpoint observations localize any minimax fit on the entire
old path; error in position plus pendant length is at most twice the noise. -/
theorem anchor_stability (x h x₀ h₀ L y₁ y₂ η : ℝ)
    (a : |h+x-y₁| ≤ η) (b : |h+L-x-y₂| ≤ η)
    (c : |h₀+x₀-y₁| ≤ η) (d : |h₀+L-x₀-y₂| ≤ η) :
    |x-x₀| + |h-h₀| ≤ 2*η := by
  simp only [abs_le] at a b c d
  rcases le_total x x₀ with hx|hx <;> rcases le_total h h₀ with hh|hh
  · rw [abs_of_nonpos (sub_nonpos.mpr hx),abs_of_nonpos (sub_nonpos.mpr hh)]; linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hx),abs_of_nonneg (sub_nonneg.mpr hh)]; linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hx),abs_of_nonpos (sub_nonpos.mpr hh)]; linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hx),abs_of_nonneg (sub_nonneg.mpr hh)]; linarith

/-- The unit-noise witness in Result 4: observations centered at one common
projection force at least unit error for every possible new placement. -/
theorem sharp_floor (y : ℝ) : 1 ≤ max |y-3| |y-5| := by
  have h := midpoint_minimax 3 5 y (by norm_num)
  norm_num at h
  exact le_max_iff.mpr h

end RobustPlacement
