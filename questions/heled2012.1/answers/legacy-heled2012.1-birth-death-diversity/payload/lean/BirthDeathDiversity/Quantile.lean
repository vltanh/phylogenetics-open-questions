module

public import BirthDeathDiversity.AnalyticDefs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace BirthDeathDiversity

open MeasureTheory Set

theorem quantile_numerator_pos {birth death u : ℝ} (hb : 0 < birth)
    (hd : death ≤ birth) (hu : u ∈ Ioo (0 : ℝ) 1) : 0 < birth - death * u := by
  have h := mul_nonneg (sub_nonneg.mpr hd) hu.1.le
  have hp := mul_pos hb (sub_pos.mpr hu.2)
  nlinarith

theorem supercriticalQuantile_nonneg {birth death u : ℝ} (hb : 0 < birth)
    (hd : death < birth) (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 ≤ supercriticalQuantile birth death u := by
  have hp : 0 < birth * (1 - u) := mul_pos hb (sub_pos.mpr hu.2)
  have hr : 1 ≤ (birth - death * u) / (birth * (1 - u)) := by
    rw [le_div_iff₀ hp]
    nlinarith [mul_nonneg (sub_nonneg.mpr hd.le) hu.1.le]
  exact div_nonneg (Real.log_nonneg hr) (sub_nonneg.mpr hd.le)

theorem criticalQuantile_nonneg {birth u : ℝ} (hb : 0 < birth)
    (hu : u ∈ Ioo (0 : ℝ) 1) : 0 ≤ criticalQuantile birth u := by
  exact div_nonneg hu.1.le (mul_nonneg hb.le (sub_nonneg.mpr hu.2.le))

theorem birthDeathQuantile_nonneg {birth death u : ℝ} (hb : 0 < birth)
    (hd : death ≤ birth) (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 ≤ birthDeathQuantile birth death u := by
  unfold birthDeathQuantile
  split_ifs with heq
  · exact criticalQuantile_nonneg hb hu
  · exact supercriticalQuantile_nonneg hb (lt_of_le_of_ne hd heq) hu

@[fun_prop] theorem measurable_birthDeathQuantile (birth death : ℝ) :
    Measurable (birthDeathQuantile birth death) := by
  unfold birthDeathQuantile supercriticalQuantile criticalQuantile
  split_ifs <;> fun_prop

theorem supercritical_cdf_inverse {birth death u : ℝ} (hb : 0 < birth)
    (hd : death < birth) (hu : u ∈ Ioo (0 : ℝ) 1) :
    supercriticalCDF birth death (supercriticalQuantile birth death u) = u := by
  have hb0 : birth ≠ 0 := ne_of_gt hb
  have hdu : birth - death * u ≠ 0 := ne_of_gt (quantile_numerator_pos hb hd.le hu)
  have hu0 : 1 - u ≠ 0 := ne_of_gt (sub_pos.mpr hu.2)
  have hr0 : birth - death ≠ 0 := ne_of_gt (sub_pos.mpr hd)
  have hv : 0 < (birth - death * u) / (birth * (1 - u)) :=
    div_pos (quantile_numerator_pos hb hd.le hu) (mul_pos hb (sub_pos.mpr hu.2))
  have hexp : Real.exp (-(birth - death) * supercriticalQuantile birth death u) =
      birth * (1 - u) / (birth - death * u) := by
    unfold supercriticalQuantile
    rw [show -(birth - death) *
        (Real.log ((birth - death * u) / (birth * (1 - u))) / (birth - death)) =
        -Real.log ((birth - death * u) / (birth * (1 - u))) by field_simp]
    rw [Real.exp_neg, Real.exp_log hv, inv_div]
  unfold supercriticalCDF
  rw [hexp]
  have hden : birth - death * (birth * (1 - u) / (birth - death * u)) ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    have he := congrArg (fun x : ℝ => x * (birth - death * u)) h
    field_simp at he
    nlinarith [mul_ne_zero hb0 hr0]
  apply (div_eq_iff hden).mpr
  have hdu2 : birth - u * death ≠ 0 := by simpa [mul_comm] using hdu
  field_simp [hdu2]
  <;> ring

theorem critical_cdf_inverse {birth u : ℝ} (hb : 0 < birth)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    criticalCDF birth (criticalQuantile birth u) = u := by
  have hb0 : birth ≠ 0 := ne_of_gt hb
  have hu0 : 1 - u ≠ 0 := ne_of_gt (sub_pos.mpr hu.2)
  have hden : 1 + birth * criticalQuantile birth u ≠ 0 :=
    ne_of_gt (by nlinarith [criticalQuantile_nonneg hb hu])
  unfold criticalCDF criticalQuantile at *
  field_simp
  <;> ring

theorem supercritical_laplace_kernel {birth death s u : ℝ} (hb : 0 < birth)
    (hd : death < birth) (hu : u ∈ Ioo (0 : ℝ) 1) :
    Real.exp (-s * supercriticalQuantile birth death u) =
      (((1 - u) / (1 - (death / birth) * u)) ^ (s / (birth - death)) : ℝ) := by
  have hb0 : birth ≠ 0 := ne_of_gt hb
  have hnum := quantile_numerator_pos hb hd.le hu
  have hp : 0 < birth * (1 - u) := mul_pos hb (sub_pos.mpr hu.2)
  have hv : 0 < (birth - death * u) / (birth * (1 - u)) := div_pos hnum hp
  have heq : (1 - u) / (1 - (death / birth) * u) =
      ((birth - death * u) / (birth * (1 - u)))⁻¹ := by
    rw [inv_div]
    field_simp
  rw [heq, Real.rpow_def_of_pos (inv_pos.mpr hv), Real.log_inv]
  unfold supercriticalQuantile
  congr 1
  ring

theorem yule_quantile {birth u : ℝ} (hb : 0 < birth)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    birthDeathQuantile birth 0 u = -Real.log (1 - u) / birth := by
  have hb0 : birth ≠ 0 := ne_of_gt hb
  rw [birthDeathQuantile, if_neg (ne_of_lt hb), supercriticalQuantile]
  simp only [zero_mul, sub_zero]
  rw [show birth / (birth * (1 - u)) = (1 - u)⁻¹ by field_simp]
  rw [Real.log_inv]

end BirthDeathDiversity
