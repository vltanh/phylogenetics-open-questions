module
public import DependentQuartets.Defs
@[expose] public noncomputable section
namespace DependentQuartets

theorem variance_cap (p : ℝ) : p*(1-p) ≤ 1/4 := by
  nlinarith [sq_nonneg (p-1/2)]

theorem four_component_bounds (u : ℝ) (hu : 0 ≤ u) (hc : u ≤ 1/4) :
    4*u^2 ≤ u ∧ 3*(4*u^2) ≤ 2*u*(2-u) := by
  constructor <;> nlinarith [mul_nonneg hu (sub_nonneg.mpr hc)]
end DependentQuartets
