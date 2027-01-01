module

public import CriticalCensus.Defs

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem normal_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t →
      c * min t 1 ≤
        2 * (∫ z : ℝ in Set.Iic (t/2), Real.exp (-(z^2)/2) / Real.sqrt (2 * Real.pi)) - 1 := by
  let f : ℝ → ℝ := fun z => Real.exp (-(z^2)/2) / Real.sqrt (2 * Real.pi)
  have hpos (z : ℝ) : 0 < f z := by
    dsimp [f]
    positivity
  have he (z : ℝ) : -(z^2)/2 = -(1/2) * z^2 := by ring
  have hg := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1/2 by norm_num)
  have hf : Integrable f := by
    simpa only [f, he] using hg.div_const (Real.sqrt (2 * Real.pi))
  have hzero : (∫ z in Set.Iic 0, f z) = 1/2 := by
    have h := intervalIntegral.integral_Iic_add_Ioi (b := 0) hg.integrableOn hg.integrableOn
    rw [integral_gaussian, integral_gaussian_Ioi, show Real.pi / (1/2) = 2 * Real.pi by ring] at h
    simp only [f, he, integral_div]
    rw [div_eq_iff (by positivity)]
    linarith
  refine ⟨f (1/2), hpos _, ?_⟩
  intro t ht
  let a := min t 1 / 2
  have ha : 0 ≤ a := div_nonneg (le_min ht zero_le_one) zero_le_two
  have hat : a ≤ t/2 := div_le_div_of_nonneg_right (min_le_left t 1) zero_le_two
  have ha₁ : a ≤ 1/2 := div_le_div_of_nonneg_right (min_le_right t 1) zero_le_two
  have hlow : f (1/2) * a ≤ ∫ z in (0 : ℝ)..(t/2), f z := by
    calc
      _ = ∫ _ in (0 : ℝ)..a, f (1/2) := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
      _ ≤ ∫ z in (0 : ℝ)..a, f z := by
        refine intervalIntegral.integral_mono_on ha intervalIntegrable_const
          hf.intervalIntegrable fun z hz => ?_
        apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
        apply Real.exp_le_exp.mpr
        exact div_le_div_of_nonneg_right
          (neg_le_neg (pow_le_pow_left₀ hz.1 (hz.2.trans ha₁) 2)) zero_le_two
      _ ≤ _ := intervalIntegral.integral_mono_interval le_rfl ha hat
        (.of_forall fun z => (hpos z).le) hf.intervalIntegrable
  rw [← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn, hzero] at hlow
  change f (1/2) * min t 1 ≤ 2 * (∫ z in Set.Iic (t/2), f z) - 1
  dsimp only [a] at hlow
  linarith

end CriticalCensus
