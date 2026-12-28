import PrincipalLikelihood.Product

noncomputable section
namespace PrincipalLikelihood

/-- Actual observed squared radii in the three-observation free-location fixture. -/
theorem witness_moment_values :
    (1 : ℚ) ^ 2 = 1 ∧ (2 : ℚ) ^ 2 = 4 ∧ (3 : ℚ) ^ 2 = 9 := by
  norm_num

/-- With a fixed origin, pair (rays 2,3) uniquely maximizes the energy saving. -/
theorem witness_origin_top_pair :
    ((4 : ℚ) + 9 > 1 + 9) ∧ (4 + 9 > 1 + 4) := by
  norm_num

/-- The rate separation in the witness is strictly positive. -/
theorem witness_rate_separation :
    (0 : ℚ) < (101 / 100) - 1 := by
  norm_num

end PrincipalLikelihood
end
