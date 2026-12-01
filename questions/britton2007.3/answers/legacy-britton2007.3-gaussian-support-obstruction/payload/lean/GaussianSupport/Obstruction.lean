import GaussianSupport.Defs

noncomputable section

namespace GaussianSupport

/-- A surrogate preserving these peaks and masses to 2.5% cannot satisfy comparison B. -/
theorem no_close_B_surrogate (p₀ p₁ m₀ m₁ : ℝ)
    (hp₀ : RelativeApprox peak₀ p₀) (hp₁ : RelativeApprox peak₁ p₁)
    (hm₀ : RelativeApprox mass₀ m₀) (hm₁ : RelativeApprox mass₁ m₁) :
    ¬p₀ * m₁ ≤ m₀ * p₁ := by
  have hp₀n : 0 ≤ p₀ := le_trans (by norm_num [peak₀]) hp₀.1
  have hp₁n : 0 ≤ p₁ := le_trans (by norm_num [peak₁]) hp₁.1
  have hlow₁ := mul_le_mul_of_nonneg_right hp₀.1
    (show (0 : ℝ) ≤ (39 / 40) * mass₁ by norm_num [mass₁])
  have hlow₂ := mul_le_mul_of_nonneg_left hm₁.1 hp₀n
  have hlow : ((39 / 40 : ℝ) * peak₀) * ((39 / 40 : ℝ) * mass₁) ≤ p₀ * m₁ :=
    hlow₁.trans hlow₂
  have hupp₁ := mul_le_mul_of_nonneg_right hm₀.2 hp₁n
  have hupp₂ := mul_le_mul_of_nonneg_left hp₁.2
    (show (0 : ℝ) ≤ (41 / 40) * mass₀ by norm_num [mass₀])
  have hupp : m₀ * p₁ ≤ ((41 / 40 : ℝ) * mass₀) * ((41 / 40 : ℝ) * peak₁) :=
    hupp₁.trans hupp₂
  have hgap : ((41 / 40 : ℝ) * mass₀) * ((41 / 40 : ℝ) * peak₁) <
      ((39 / 40 : ℝ) * peak₀) * ((39 / 40 : ℝ) * mass₁) := by
    norm_num [mass₀, mass₁, peak₀, peak₁]
  intro h
  exact (not_le.mpr hgap) (hlow.trans (h.trans hupp))

end GaussianSupport
