import MultiplicityBalance.Defs

set_option autoImplicit false

namespace MultiplicityBalance

open MeasureTheory Set

/-- Integrating the conditional CFN mismatch against the actual Exp(1)
coalescent waiting-time density gives `mscMismatch`. -/
theorem msc_pair_integral {h : ℝ} (hh : 0 < h) (t : ℝ) :
    (∫ x : ℝ in Ioi 0,
      Real.exp (-x) * ((1 - Real.exp (-h * (t + x))) / 2)) =
      mscMismatch h t := by
  have hn : -(1 + h) < 0 := by linarith
  have h0 := integrableOn_exp_neg_Ioi (0 : ℝ)
  have h1 := (integrableOn_exp_mul_Ioi hn (0 : ℝ)).const_mul (Real.exp (-h * t))
  have hex (x : ℝ) :
      Real.exp (-x) * ((1 - Real.exp (-h * (t + x))) / 2) =
        (Real.exp (-x) - Real.exp (-h * t) * Real.exp (-(1 + h) * x)) / 2 := by
    have he : Real.exp (-x) * Real.exp (-h * (t + x)) =
        Real.exp (-h * t) * Real.exp (-(1 + h) * x) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc
      _ = (Real.exp (-x) - Real.exp (-x) * Real.exp (-h * (t + x))) / 2 := by ring
      _ = _ := by rw [he]
  simp_rw [hex]
  rw [integral_div, integral_sub h0 h1, integral_const_mul,
    integral_exp_neg_Ioi_zero, integral_exp_mul_Ioi hn]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
  unfold mscMismatch
  ring

end MultiplicityBalance
