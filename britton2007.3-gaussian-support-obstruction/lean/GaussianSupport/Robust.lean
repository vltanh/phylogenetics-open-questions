import GaussianSupport.RobustDefs
import GaussianSupport.Peaks

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace GaussianSupport

theorem k8_pos : 0 < k8 := by norm_num [k8]
theorem k4_pos : 0 < k4 := by norm_num [k4]

private theorem monomial_primitive (c x : ℝ) (n : ℕ) :
    HasDerivAt (fun y : ℝ => c / (n + 1 : ℝ) * y ^ (n + 1))
      (c * x ^ n) x := by
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  convert (hasDerivAt_pow (n + 1) x).const_mul (c / (n + 1 : ℝ)) using 1
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  field_simp [hn] <;> ring

theorem gPrimitive_derivative (c : Fin 19 → ℝ) (v x : ℝ) :
    HasDerivAt (gPrimitive c v) (gPolynomial c v x) x := by
  simpa only [gPrimitive, gPolynomial] using
    (HasDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => monomial_primitive (c i * v ^ i.val) x i.val))

theorem integral_gPolynomial (c : Fin 19 → ℝ) (v : ℝ) :
    (∫ x in (0 : ℝ)..1, gPolynomial c v x) = gIntegral c v := by
  have hc : Continuous (gPolynomial c v) := by unfold gPolynomial; fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => gPrimitive_derivative c v x) (hc.intervalIntegrable (0 : ℝ) 1)
  simpa [gPrimitive, gIntegral, pow_succ] using h

theorem kernel8_polynomial (v x : ℝ) :
    gKernel 8 v x = gPolynomial coefficients8 v x := by
  norm_num [gKernel, gPolynomial, coefficients8, Fin.sum_univ_succ]
  ring

theorem kernel4_polynomial (v x : ℝ) :
    gKernel 4 v x = gPolynomial coefficients4 v x := by
  norm_num [gKernel, gPolynomial, coefficients4, Fin.sum_univ_succ]
  ring

theorem gMass8_integral (v : ℝ) : gMass 8 v = gIntegral coefficients8 v := by
  unfold gMass
  simp_rw [kernel8_polynomial]
  exact integral_gPolynomial coefficients8 v

theorem gMass4_integral (v : ℝ) : gMass 4 v = gIntegral coefficients4 v := by
  unfold gMass
  simp_rw [kernel4_polynomial]
  exact integral_gPolynomial coefficients4 v

/-- A polynomial identity, independently generated using rational Bernstein conversion. -/
theorem robust_bernstein_identity (v : ℝ) :
    k8 * gMass 4 v - k4 * gMass 8 v =
      robustBernstein ((100 * v - 51) / 49) / robustDenominator := by
  rw [gMass4_integral, gMass8_integral]
  norm_num [gIntegral, coefficients4, coefficients8, k8, k4,
    robustBernstein, robustCoefficient, robustDenominator, Fin.sum_univ_succ]
  ring

theorem robust_coefficient_positive (i : Fin 19) : 0 < robustCoefficient i := by
  fin_cases i <;> norm_num [robustCoefficient]

theorem robust_bernstein_positive {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 < robustBernstein u := by
  have h1u : 0 ≤ 1 - u := by linarith
  unfold robustBernstein
  apply Finset.sum_pos'
  · intro i _
    exact mul_nonneg
      (mul_nonneg (robust_coefficient_positive i).le (pow_nonneg hu0 _))
      (pow_nonneg h1u _)
  · by_cases hlt : u < 1
    · refine ⟨(0 : Fin 19), Finset.mem_univ _, ?_⟩
      have hpos : 0 < 1 - u := by linarith
      simpa only [Fin.val_zero, pow_zero, mul_one, Nat.sub_zero] using
        mul_pos (robust_coefficient_positive 0) (pow_pos hpos 18)
    · have heq : u = 1 := le_antisymm hu1 (le_of_not_gt hlt)
      refine ⟨(18 : Fin 19), Finset.mem_univ _, ?_⟩
      norm_num [heq, robustCoefficient]

theorem kernel_mass_cross_reversal {v : ℝ} (hv0 : 51 / 100 ≤ v) (hv1 : v ≤ 1) :
    k4 * gMass 8 v < k8 * gMass 4 v := by
  have hu0 : 0 ≤ (100 * v - 51) / 49 := by linarith
  have hu1 : (100 * v - 51) / 49 ≤ 1 := by linarith
  have h := div_pos (robust_bernstein_positive hu0 hu1)
    (show 0 < robustDenominator by norm_num [robustDenominator])
  rw [← robust_bernstein_identity] at h
  linarith

theorem kernel_mass_reversal {v : ℝ} (hv0 : 51 / 100 ≤ v) (hv1 : v ≤ 1) :
    gMass 8 v / k8 < gMass 4 v / k4 := by
  apply (div_lt_div_iff₀ k8_pos k4_pos).mpr
  nlinarith [kernel_mass_cross_reversal hv0 hv1]

theorem kernel_positive {s : ℕ} {v x : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v < 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < gKernel s v x := by
  have hprod : 0 ≤ v * x := mul_nonneg hv0 hx.1
  have hupper : v * x ≤ v := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hx.2 hv0
  unfold gKernel
  apply mul_pos
  · apply pow_pos; linarith
  · apply pow_pos; linarith

theorem gMass_positive (s : ℕ) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    0 < gMass s v := by
  have hc : Continuous (gKernel s v) := by unfold gKernel; fun_prop
  unfold gMass
  refine intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1)
    hc.continuousOn ?_ ?_
  · intro x hx
    exact (kernel_positive (s := s) hv0 hv1 ⟨hx.1.le, hx.2⟩).le
  · refine ⟨0, by norm_num, ?_⟩
    norm_num [gKernel]

theorem kernel8_peak {v : ℝ} (hv0 : 51 / 100 ≤ v) (hv1 : v < 1) :
    1 / (9 * v) ∈ Set.Ioo (0 : ℝ) 1 ∧
    gKernel 8 v (1 / (9 * v)) = k8 ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, gKernel 8 v x ≤ k8 := by
  have hv : 0 < v := by linarith
  refine ⟨⟨by positivity, ?_⟩, ?_, ?_⟩
  · apply (div_lt_one (by positivity : 0 < 9 * v)).mpr
    linarith
  · unfold gKernel k8
    have he : v * (1 / (9 * v)) = 1 / 9 := by field_simp [ne_of_gt hv]
    rw [he]
    norm_num
  · intro x hx
    have hprod : 0 ≤ v * x := mul_nonneg hv.le hx.1
    have hupper : v * x ≤ v := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hx.2 hv.le
    exact weighted_peak_le 10 8 (1 + v * x) (1 - v * x) (10 / 9) (8 / 9)
      (by linarith) (by linarith) (by norm_num) (by norm_num) (by ring)

theorem kernel4_peak {v : ℝ} (hv0 : 51 / 100 ≤ v) (hv1 : v < 1) :
    3 / (7 * v) ∈ Set.Ioo (0 : ℝ) 1 ∧
    gKernel 4 v (3 / (7 * v)) = k4 ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, gKernel 4 v x ≤ k4 := by
  have hv : 0 < v := by linarith
  refine ⟨⟨by positivity, ?_⟩, ?_, ?_⟩
  · apply (div_lt_one (by positivity : 0 < 7 * v)).mpr
    linarith
  · unfold gKernel k4
    have he : v * (3 / (7 * v)) = 3 / 7 := by field_simp [ne_of_gt hv]
    rw [he]
    norm_num
  · intro x hx
    have hprod : 0 ≤ v * x := mul_nonneg hv.le hx.1
    have hupper : v * x ≤ v := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hx.2 hv.le
    exact weighted_peak_le 10 4 (1 + v * x) (1 - v * x) (10 / 7) (4 / 7)
      (by linarith) (by linarith) (by norm_num) (by norm_num) (by ring)

theorem robust_support_reversal {v : ℝ} (hv0 : 51 / 100 ≤ v) (hv1 : v < 1) :
    robustPosterior v < robustProfile v := by
  have hv : 0 ≤ v := by linarith
  have hm8 := gMass_positive 8 hv hv1
  have hm4 := gMass_positive 4 hv hv1
  have hk8 := k8_pos
  have hk4 := k4_pos
  have hc : 0 < 2 * (1 - v) ^ 4 := by
    have : 0 < 1 - v := by linarith
    positivity
  have hcross := kernel_mass_cross_reversal hv0 hv1.le
  unfold robustPosterior robustProfile
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_pos hc (sub_pos.mpr hcross)]

end GaussianSupport
