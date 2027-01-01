module

public import CriticalCensus.Coordinates

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem wave_zero : wave 0 = 1 := by
  simp [wave]

theorem wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  simp only [wave, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem wave_neg (x : ℝ) : wave (-x) = (wave x)⁻¹ := by
  simp [wave, Complex.exp_neg]

theorem wave_norm (x : ℝ) : ‖wave x‖ = 1 := by
  simp [wave, Complex.norm_exp]

end CriticalCensus
