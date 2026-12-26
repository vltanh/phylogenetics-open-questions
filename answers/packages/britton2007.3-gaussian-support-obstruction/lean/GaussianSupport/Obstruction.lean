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


/-- At standardized scores (1,2,1) the middle topology wins. The inputs u and v
are the Gaussian distribution values at 1 and 2. -/
theorem star_weight_reversal (r u v : ℝ) (hr : 0 < r)
    (hvol : 9 < r ^ 2 ∧ r ^ 2 < 16) (hu : 1/2 < u) (huv : u < v) (hv : v < 1) :
    1 < Real.exp (3/2) ∧ r * u < Real.exp (3/2) * v ∧
    u < Real.exp (3/2) * v ∧
    Real.exp (3/2) * v / (r * u + Real.exp (3/2) * v + u) <
      Real.exp (3/2) / (1 + Real.exp (3/2) + 1) := by
  have hr3 : 3 < r := by nlinarith [hvol.1]
  have hr4 : r < 4 := by nlinarith [hvol.2]
  have hp : 4 < Real.exp (3/2) := by
    have h : (1 + 1/8 : ℝ) ≤ Real.exp (1/8) := by
      linarith [Real.add_one_le_exp (1/8)]
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 + 1/8) h 12
    rw [← Real.exp_nat_mul] at hh
    norm_num at hh
    linarith
  have hu' : 0 < u := by linarith
  have hv' : 0 < v := by linarith
  have h1 : r * u < Real.exp (3/2) * v :=
    mul_lt_mul (hr4.trans hp) huv.le hu' (Real.exp_pos _).le
  refine ⟨by linarith, h1, lt_trans (by nlinarith) h1, ?_⟩
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hh : 2 * v < r * u + u := by nlinarith
  nlinarith [mul_pos (Real.exp_pos ((3 : ℝ)/2)) (sub_pos.mpr hh)]

end GaussianSupport
