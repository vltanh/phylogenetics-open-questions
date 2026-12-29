module

public import LogDetBound.ModeDefs
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
namespace LogDetBound

noncomputable section

open Real MeasureTheory

theorem mode_integral (N a s : ℝ) (hN : 0 < N) (hs : 0 < s) :
    (∫ t : ℝ in Set.Ioi 0, N⁻¹ * exp (-N⁻¹*t) * exp (-s*(a+t))) = mode N a s := by
  have he (t : ℝ) : N⁻¹ * exp (-N⁻¹*t) * exp (-s*(a+t)) =
      (N⁻¹ * exp (-s*a)) * exp (-(N⁻¹ + s)*t) := by
    rw [mul_assoc,mul_assoc,← Real.exp_add,← Real.exp_add]
    congr 2
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (add_pos (inv_pos.mpr hN) hs)),
    mode, mul_zero, Real.exp_zero]
  field_simp

theorem stretch_integral (r a b w : ℝ) (hr : 0 < r) :
    (∫ t : ℝ in (0 : ℝ)..(b-a), r * exp (-r*t) * exp (-(a+t))) +
      exp (-r*(b-a))*w = stretch r a b w := by
  have he (t : ℝ) : r * exp (-r*t) * exp (-(a+t)) =
      (r * exp (-a)) * exp (-(1+r)*t) := by
    rw [mul_assoc,mul_assoc,← Real.exp_add,← Real.exp_add]
    congr 2
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr (add_pos one_pos hr).ne'),
    integral_exp,smul_eq_mul,mul_zero,Real.exp_zero,stretch]
  field_simp
  ring

end

end LogDetBound
