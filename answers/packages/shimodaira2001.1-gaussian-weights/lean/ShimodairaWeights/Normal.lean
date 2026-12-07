module

public import ShimodairaWeights.Defs

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators

namespace ShimodairaWeights

private theorem shifted_cdf_integral (h t : ℝ) :
    normalCDF (t - h) = ∫ x in Iic t, gaussianPDFReal h 1 x := by
  have hMap : standardNormal.map (fun x => x + h) = gaussianReal h 1 := by
    simpa [standardNormal] using (gaussianReal_map_add_const (μ := 0) (v := 1) h)
  have hPre : (fun x : ℝ => x + h) ⁻¹' Iic t = Iic (t - h) := by
    ext x
    simp [le_sub_iff_add_le]
  have hSet := congrArg (fun μ : Measure ℝ => μ (Iic t)) hMap
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic, hPre,
    gaussianReal_apply_eq_integral h (by norm_num)] at hSet
  unfold normalCDF
  rw [measureReal_def, hSet, ENNReal.toReal_ofReal]
  exact integral_nonneg (gaussianPDFReal_nonneg h 1)

private theorem normal_integral (t : ℝ) :
    normalCDF t = ∫ x in Iic t, gaussianPDFReal 0 1 x := by
  simpa using shifted_cdf_integral 0 t

theorem normal_deriv (t : ℝ) :
    HasDerivAt normalCDF (gaussianPDFReal 0 1 t) t := by
  have hCont : Continuous (gaussianPDFReal 0 1) := by
    unfold gaussianPDFReal
    fun_prop
  have hInt := (integrable_gaussianPDFReal 0 1)
  have hFn : normalCDF = fun u => normalCDF t + ∫ x in t..u, gaussianPDFReal 0 1 x := by
    funext u
    rw [← intervalIntegral.integral_Iic_sub_Iic hInt.integrableOn hInt.integrableOn,
      normal_integral u, normal_integral t]
    ring
  nth_rw 1 [hFn]
  exact (intervalIntegral.integral_hasDerivAt_right (hCont.intervalIntegrable _ _)
    hCont.stronglyMeasurable.stronglyMeasurableAtFilter hCont.continuousAt).const_add _

theorem normalCDF_strictMono : StrictMono normalCDF := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(normal_deriv t).deriv]
  exact gaussianPDFReal_pos 0 1 t (by norm_num)

theorem normalCDF_continuous : Continuous normalCDF :=
  continuous_iff_continuousAt.mpr fun t => (normal_deriv t).continuousAt

theorem normalCDF_positive (t : ℝ) : 0 < normalCDF t :=
  (measureReal_nonneg (μ := standardNormal) (s := Iic (t - 1))).trans_lt
    (normalCDF_strictMono (by linarith))

theorem normalCDF_lt_one (t : ℝ) : normalCDF t < 1 := by
  refine (normalCDF_strictMono (show t < t + 1 by linarith)).trans_le ?_
  rw [normalCDF, ← cdf_eq_real]
  exact cdf_le_one _ _

theorem normal_atBot : Tendsto normalCDF atBot (𝓝 0) := by
  rw [show normalCDF = ⇑(cdf standardNormal) from funext (fun x => (cdf_eq_real _ x).symm)]
  exact tendsto_cdf_atBot standardNormal

theorem normal_atTop : Tendsto normalCDF atTop (𝓝 1) := by
  rw [show normalCDF = ⇑(cdf standardNormal) from funext (fun x => (cdf_eq_real _ x).symm)]
  exact tendsto_cdf_atTop standardNormal

theorem gaussian_shift_density (h x : ℝ) :
    gaussianPDFReal h 1 x =
      Real.exp (h * x - h ^ 2 / 2) * gaussianPDFReal 0 1 x := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

private theorem ratio_bound (h t : ℝ) (hh : 0 < h) :
    normalCDF (t - h) < Real.exp (h * t - h ^ 2 / 2) * normalCDF t := by
  let c := Real.exp (h * t - h ^ 2 / 2)
  let g := fun x => c * gaussianPDFReal 0 1 x - gaussianPDFReal h 1 x
  have hg : Integrable g :=
    ((integrable_gaussianPDFReal 0 1).const_mul c).sub (integrable_gaussianPDFReal h 1)
  have hnonneg (x : ℝ) (hx : x ≤ t) : 0 ≤ g x := by
    have hExp : Real.exp (h * x - h^2 / 2) ≤ c := by
      simp only [c, Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left hx hh.le]
    dsimp [g]
    rw [gaussian_shift_density h x]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hExp (gaussianPDFReal_nonneg 0 1 x))
  have hpos (x : ℝ) (hx : x < t) : 0 < g x := by
    have hExp : Real.exp (h * x - h^2 / 2) < c := by
      simp only [c, Real.exp_lt_exp]
      linarith [mul_lt_mul_of_pos_left hx hh]
    dsimp [g]
    rw [gaussian_shift_density h x]
    exact sub_pos.mpr (mul_lt_mul_of_pos_right hExp (gaussianPDFReal_pos 0 1 x (by norm_num)))
  have hI : 0 < ∫ x in Iic t, g x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae ?_ hg.integrableOn]
    · refine lt_of_lt_of_le (show 0 < volume (Ioo (t - 1) t) by simp) (measure_mono ?_)
      intro x hx
      exact ⟨(hpos x hx.2).ne', hx.2.le⟩
    · exact (ae_restrict_mem measurableSet_Iic).mono fun x hx => hnonneg x hx
  change 0 < ∫ x in Iic t, c * gaussianPDFReal 0 1 x - gaussianPDFReal h 1 x at hI
  rw [integral_sub ((integrable_gaussianPDFReal 0 1).const_mul c).integrableOn
    (integrable_gaussianPDFReal h 1).integrableOn, integral_const_mul, ← normal_integral,
    ← shifted_cdf_integral] at hI
  exact sub_pos.mp hI

private theorem ratio_deriv (h t : ℝ) :
    HasDerivAt (ratio h)
      ((gaussianPDFReal 0 1 (t - h) * normalCDF t -
        normalCDF (t - h) * gaussianPDFReal 0 1 t) / (normalCDF t)^2) t := by
  have hComp := (normal_deriv (t - h)).comp t ((hasDerivAt_id t).sub_const h)
  have hf : ratio h = (normalCDF ∘ fun x => x - h) / normalCDF := rfl
  rw [hf]
  simpa only [id_eq, Function.comp_apply, mul_one] using
    hComp.div (normal_deriv t) (normalCDF_positive t).ne'

private theorem ratio_pos (h t : ℝ) : 0 < ratio h t :=
  div_pos (normalCDF_positive _) (normalCDF_positive _)

private theorem ratio_lt_one (h t : ℝ) (hh : 0 < h) : ratio h t < 1 :=
  (div_lt_one (normalCDF_positive t)).mpr (normalCDF_strictMono (by linarith))

theorem gaussian_ratio_increases (h : ℝ) (hh : 0 < h) :
    StrictMono (ratio h) ∧ Continuous (ratio h) ∧
      Set.range (ratio h) = Set.Ioo 0 1 := by
  have hStrict : StrictMono (ratio h) := by
    apply strictMono_of_deriv_pos
    intro t
    rw [(ratio_deriv h t).deriv]
    apply div_pos _ (sq_pos_of_pos (normalCDF_positive t))
    rw [sub_pos]
    have hPDF : gaussianPDFReal 0 1 (t - h) = gaussianPDFReal h 1 t := by
      simp [gaussianPDFReal]
    rw [hPDF, gaussian_shift_density h t]
    have h' := mul_lt_mul_of_pos_right (ratio_bound h t hh)
      (gaussianPDFReal_pos 0 1 t (by norm_num))
    simpa [mul_right_comm] using h'
  have hCont : Continuous (ratio h) :=
    continuous_iff_continuousAt.mpr fun t => (ratio_deriv h t).continuousAt
  refine ⟨hStrict, hCont, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨t,rfl⟩
    exact ⟨ratio_pos h t, ratio_lt_one h t hh⟩
  · have hLeft : Tendsto (ratio h) atBot (𝓝 0) := by
      have hExp : Tendsto (fun t : ℝ => Real.exp (h * t - h^2 / 2)) atBot (𝓝 0) := by
        apply Real.tendsto_exp_atBot.comp
        simpa [sub_eq_add_neg, add_comm] using
          tendsto_atBot_add_const_right atBot (-(h ^ 2 / 2))
            ((tendsto_const_mul_atBot_of_pos hh).mpr tendsto_id)
      apply squeeze_zero' (Eventually.of_forall fun t => (ratio_pos h t).le) _ hExp
      exact Eventually.of_forall fun t => (div_le_iff₀ (normalCDF_positive t)).mpr (ratio_bound h t hh).le
    have hRight : Tendsto (ratio h) atTop (𝓝 1) := by
      have hT : Tendsto (fun t : ℝ => t - h) atTop atTop := by
        simpa [sub_eq_add_neg, add_comm] using tendsto_atTop_add_const_right atTop (-h) tendsto_id
      change Tendsto ((normalCDF ∘ fun x => x - h) / normalCDF) atTop (𝓝 1)
      simpa using (normal_atTop.comp hT).div normal_atTop one_ne_zero
    have hImage := isPreconnected_univ.intermediate_value_Ioo (by simp) (by simp)
      hCont.continuousOn hLeft hRight
    simpa only [Set.image_univ] using hImage

end ShimodairaWeights
