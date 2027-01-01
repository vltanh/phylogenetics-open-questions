module

public import Wastral.Basic.Probability.ExponentialIntegrals

/-! # Exponential waiting times before an outgroup joins -/

@[expose] public noncomputable section

open Real MeasureTheory ProbabilityTheory Set

namespace CasterGTR

def kernel (a b t : ℝ) := (exp (-b*t) - exp (-a*t)) / (a-b)

def clockMean (l j w T z₀ z₁ z₂ : ℝ) : ℝ :=
  ∫ u, if u < T then exp (-l*u) * (∫ v,
    if v < T-u then z₂ * exp (-j*v) * exp (-w*(T-u-v))
    else z₁ * exp (-j*(T-u)) ∂expMeasure 1)
    else z₀ * exp (-l*T) ∂expMeasure 3

private theorem integral_kernel {a b : ℝ} (hab : a ≠ b) (t : ℝ) :
    ∫ x in 0..t, exp (-a*x) * exp (-b*(t-x)) = kernel a b t := by
  have h : ∀ x, exp (-a*x) * exp (-b*(t-x)) = exp (-b*t) * exp ((b-a)*x) := by
    intro x
    rw [← exp_add, ← exp_add]
    ring_nf
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left exp (sub_ne_zero.mpr hab.symm),
    integral_exp, mul_zero, exp_zero, smul_eq_mul, kernel,
    show -a*t = -b*t + (b-a)*t by ring, exp_add]
  field_simp
  ring

private theorem clock_split {r T : ℝ} (hr : 0 < r) (hT : 0 < T)
    (l z : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ u, if u < T then exp (-l*u) * f (T-u) else z * exp (-l*T) ∂expMeasure r) =
      z * exp (-(r+l)*T) + r * ∫ u in 0..T, exp (-(r+l)*u) * f (T-u) := by
  have := isProbabilityMeasure_expMeasure hr
  have hc : Continuous (fun u => exp (-l*u) * f (T-u)) := by fun_prop
  have hi : IntegrableOn (fun u => exp (-l*u) * f (T-u)) (Iio T) (expMeasure r) := by
    refine (hc.integrableOn_Icc (a := 0) (b := T)).mono_set_ae ?_
    filter_upwards [ae_nonneg_expMeasure r] with u hu
    exact fun h => ⟨hu, (mem_Iio.mp h).le⟩
  change (∫ u, (Iio T).piecewise (fun u => exp (-l*u) * f (T-u))
    (fun _ => z * exp (-l*T)) u ∂expMeasure r) = _
  rw [integral_piecewise measurableSet_Iio hi (integrableOn_const (measure_ne_top _ _)),
    compl_Iio, setIntegral_const, expMeasure_real_Ici hr hT.le, smul_eq_mul, add_comm]
  congr 1
  · rw [show -(r+l)*T = -(r*T) + -l*T by ring, exp_add]
    ring
  · rw [← integral_indicator measurableSet_Iio, integral_expMeasure hr]
    simp_rw [← indicator_mul_right (Iio T) (fun u => r * exp (-(r*u)))]
    rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [show -(r+l)*u = -(r*u) + -l*u by ring, exp_add]
    ring

private theorem inner_clock (j w t z₁ z₂ : ℝ) (ht : 0 < t) (hbd : 1+j ≠ w) :
    (∫ v, if v < t then z₂ * exp (-j*v) * exp (-w*(t-v))
      else z₁ * exp (-j*t) ∂expMeasure 1) =
      z₁ * exp (-(1+j)*t) + z₂ * kernel (1+j) w t := by
  have h : ∀ v, z₂ * exp (-j*v) * exp (-w*(t-v)) =
      exp (-j*v) * (z₂ * exp (-w*(t-v))) := by
    intro v
    ring
  simp_rw [h]
  rw [clock_split one_pos ht j z₁ (fun s => z₂ * exp (-w*s)) (by fun_prop), one_mul]
  simp_rw [mul_left_comm (exp _) z₂]
  rw [intervalIntegral.integral_const_mul, integral_kernel hbd]

private theorem outer_integral {a b w : ℝ} (hab : a ≠ b) (had : a ≠ w) (T z₁ z₂ : ℝ) :
    (∫ u in 0..T, exp (-a*u) * (z₁ * exp (-b*(T-u)) + z₂ * kernel b w (T-u))) =
      z₁ * kernel a b T + z₂ * ((kernel a w T - kernel a b T) / (b-w)) := by
  let F := fun c u => exp (-a*u) * exp (-c*(T-u))
  have hi (c : ℝ) : IntervalIntegrable (F c) volume 0 T :=
    (show Continuous (F c) by unfold F; fun_prop).intervalIntegrable _ _
  have h (u : ℝ) :
      exp (-a*u) * (z₁ * exp (-b*(T-u)) + z₂ * kernel b w (T-u)) =
        z₁ * F b u + z₂ * ((F w u - F b u) / (b-w)) := by
    unfold kernel F
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_add ((hi b).const_mul _)
      ((((hi w).sub (hi b)).div_const _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div, intervalIntegral.integral_sub (hi w) (hi b)]
  unfold F
  rw [integral_kernel hab, integral_kernel had]

/-- Paper `lem:clocksum`. -/
theorem clock_evaluation (l j w T z₀ z₁ z₂ : ℝ) (hT : 0 < T)
    (hab : 3+l ≠ 1+j) (had : 3+l ≠ w) (hbd : 1+j ≠ w) :
    clockMean l j w T z₀ z₁ z₂ =
      z₀ * exp (-(3+l)*T) + 3 * (z₁ * kernel (3+l) (1+j) T +
        z₂ * ((kernel (3+l) w T - kernel (3+l) (1+j) T) / (1+j-w))) := by
  let f := fun t => z₁ * exp (-(1+j)*t) + z₂ * kernel (1+j) w t
  have hf : Continuous f := by unfold f kernel; fun_prop
  rw [← outer_integral hab had, ← clock_split (by norm_num : (0 : ℝ) < 3) hT l z₀ f hf]
  unfold clockMean
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  by_cases hu : u < T
  · simp only [ite_eq_left hu, inner_clock j w _ z₁ z₂ (sub_pos.mpr hu) hbd, f]
  · simp only [ite_eq_right hu]

end CasterGTR
