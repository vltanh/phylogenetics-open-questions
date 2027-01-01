module

public import CriticalCensus.Discrete
public import CriticalCensus.FourierEstimate

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem cell_phase {d : ℕ} {L : Frame d} {r : ℝ} (hr : 0 < r)
    {z y : Vec d} (h : r • (z-y) ∈ shape L) (x t : Vec d) :
    ‖wave (-dotProduct t (L (y-x))) - wave (-dotProduct t (L (z-x)))‖ ≤
      2 * Real.pi * d * ‖t‖ / r := by
  have hsize : ‖L (z-y)‖ ≤ r⁻¹ := by
    apply domain_bound (inv_pos.mpr hr)
    change (r⁻¹)⁻¹ • L (z-y) ∈ cube d
    rw [inv_inv, ← map_smul]
    exact h
  have hdot : |dotProduct t (L (z-y))| ≤ d * ‖t‖ / r := by
    rw [← Real.norm_eq_abs, dotProduct]
    calc
      _ ≤ ∑ i, ‖t i * L (z-y) i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin d, ‖t‖ * r⁻¹ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm t i) ((norm_le_pi_norm _ i).trans hsize)
          (norm_nonneg _) (norm_nonneg _)
      _ = _ := by simp [div_eq_mul_inv, mul_assoc]
  have harg : -dotProduct t (L (y-x)) =
      dotProduct t (L (z-y)) + -dotProduct t (L (z-x)) := by
    simp only [map_sub, dotProduct_sub]
    ring
  rw [harg, wave_add, ← sub_one_mul, norm_mul, wave_norm, mul_one]
  refine (wave_upper _).trans ?_
  rw [mul_assoc (2 * Real.pi), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hdot (by positivity)

theorem outside_window {d : ℕ} {r : ℝ} (hr : 0 < r) {t : Vec d}
    (ht : t ∉ window d r) : 1 ≤ 2 * ‖t‖ / r := by
  by_contra! h
  apply ht
  intro i
  have hi : |(r⁻¹ • t) i| < 1/2 := by
    rw [← Real.norm_eq_abs]
    refine (norm_le_pi_norm _ _).trans_lt ?_
    rw [norm_rescale hr]
    rw [mul_div_assoc] at h
    linarith only [h]
  exact ⟨(abs_lt.mp hi).1.le, (abs_lt.mp hi).2⟩

end CriticalCensus
