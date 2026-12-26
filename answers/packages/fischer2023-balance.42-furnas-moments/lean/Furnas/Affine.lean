module

public import Furnas.RankBlocks

@[expose] public noncomputable section
namespace Furnas

theorem yule_deficit_threshold (c v x : ℝ)
    (hc : 0 < c) (hv : 0 ≤ v) (hv1 : v < 1) (hx : 0 ≤ x) :
    4*c*v / Real.sqrt (1-v^2) ≤ x ↔ v ≤ x / Real.sqrt (x^2+16*c^2) := by
  have hv2 : 0 < 1-v^2 := by nlinarith
  have hx2 : 0 < x^2+16*c^2 := by positivity
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hv2), le_div_iff₀ (Real.sqrt_pos.mpr hx2)]
  rw [← sq_le_sq₀ (by positivity : 0 ≤ 4*c*v) (by positivity : 0 ≤ x*Real.sqrt (1-v^2))]
  rw [← sq_le_sq₀ (by positivity : 0 ≤ v*Real.sqrt (x^2+16*c^2)) hx]
  rw [mul_pow x, mul_pow v, Real.sq_sqrt hv2.le, Real.sq_sqrt hx2.le]
  constructor <;> intro h <;> nlinarith only [h]

/-- The first cylinder has different probabilities under the PDA limit
and the uniform reference measure on the affine intervals. -/
theorem first_cylinder_discrepancy (ρ c : ℝ) (hc : Constants ρ c) :
    U ρ 1 1 = 0 ∧ q 1 = 1/2 ∧ ρ < q 1 := by
  have hρ := hc.2.1
  have hq : q 1 = 1/2 := by norm_num [q,cat]
  refine ⟨?_, hq, hq ▸ hρ⟩
  simp [U, L]

end Furnas
