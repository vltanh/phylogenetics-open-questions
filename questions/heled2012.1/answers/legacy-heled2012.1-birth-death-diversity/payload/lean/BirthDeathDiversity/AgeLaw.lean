module

public import BirthDeathDiversity.AnalyticDefs
public import BirthDeathDiversity.Quantile
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace BirthDeathDiversity

open MeasureTheory Set ProbabilityTheory

theorem rankAgeMeasure_probability (n k : ℕ) (hk : 1 ≤ k) :
    IsProbabilityMeasure (rankAgeMeasure n k) := by
  apply isProbabilityMeasureBeta
  · positivity
  · exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 1) hk)

theorem beta_ae_unit_interval (a b : ℝ) :
    ∀ᵐ u ∂betaMeasure a b, u ∈ Ioo (0 : ℝ) 1 := by
  unfold betaMeasure betaPDF
  rw [ae_withDensity_iff ((measurable_betaPDFReal a b).ennreal_ofReal)]
  filter_upwards [] with u hu
  by_contra h
  have h' : ¬(0 < u ∧ u < 1) := by simpa only [Set.mem_Ioo] using h
  exact hu (by simp [betaPDFReal, h'])

theorem rank_age_integral (n k : ℕ) (hk : 1 ≤ k) (f : ℝ → ℝ) :
    (∫ u, f u ∂rankAgeMeasure n k) =
      (1 / beta ((n - k : ℕ) + 1) k) *
        ∫ u in Ioo (0 : ℝ) 1, u ^ (n - k) * (1 - u) ^ (k - 1) * f u := by
  unfold rankAgeMeasure betaMeasure betaPDF
  rw [integral_withDensity_eq_integral_toReal_smul
    ((measurable_betaPDFReal _ _).ennreal_ofReal) (by simp)]
  rw [← integral_const_mul, ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards [] with u
  by_cases hu : u ∈ Ioo (0 : ℝ) 1
  · have ha : (0 : ℝ) < (n - k : ℕ) + 1 := by positivity
    have hb : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 1) hk)
    have hp := (betaPDFReal_pos hu.1 hu.2 ha hb).le
    have hu' : 0 < u ∧ u < 1 := ⟨hu.1, hu.2⟩
    rw [Set.indicator_of_mem hu, smul_eq_mul, ENNReal.toReal_ofReal hp,
      betaPDFReal, if_pos hu']
    rw [add_sub_cancel_right,
      show (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hk]; norm_num,
      Real.rpow_natCast, Real.rpow_natCast]
    ring
  · have hu' : ¬(0 < u ∧ u < 1) := by simpa only [Set.mem_Ioo] using hu
    simp [hu, betaPDFReal, hu']

theorem laplace_kernel_integrable {n k : ℕ} (hk : 1 ≤ k)
    {birth death s : ℝ} (hb : 0 < birth) (hd : death ≤ birth) (hs : 0 ≤ s) :
    Integrable (fun u => Real.exp (-s * birthDeathQuantile birth death u))
      (rankAgeMeasure n k) := by
  letI := rankAgeMeasure_probability n k hk
  apply Integrable.of_bound (by fun_prop) 1
  filter_upwards [beta_ae_unit_interval ((n - k : ℕ) + 1) k] with u hu
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs)
    (birthDeathQuantile_nonneg hb hd hu)

theorem rank_laplace_unit_interval {n k : ℕ} (hk : 1 ≤ k)
    {birth death s : ℝ} (hb : 0 < birth) (hd : death ≤ birth) (hs : 0 ≤ s) :
    (∫ u, Real.exp (-s * birthDeathQuantile birth death u) ∂rankAgeMeasure n k)
      ∈ Icc (0 : ℝ) 1 := by
  letI := rankAgeMeasure_probability n k hk
  refine ⟨integral_nonneg (fun _ => (Real.exp_pos _).le), ?_⟩
  have h := integral_mono_ae (laplace_kernel_integrable (n := n) hk hb hd hs)
    (integrable_const (μ := rankAgeMeasure n k) (1 : ℝ)) ?_
  · simpa using h
  · filter_upwards [beta_ae_unit_interval ((n - k : ℕ) + 1) k] with u hu
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs)
        (birthDeathQuantile_nonneg hb hd hu))

end BirthDeathDiversity
