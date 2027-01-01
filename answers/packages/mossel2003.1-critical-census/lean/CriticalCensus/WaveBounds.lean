module

public import CriticalCensus.Phases

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem wave_chord (x : ℝ) (hx : x ∈ Set.Ico (-(1/2:ℝ)) (1/2)) :
    4 * |x| ≤ ‖wave x - 1‖ := by
  sorry

theorem wave_upper (x : ℝ) : ‖wave x - 1‖ ≤ 2 * Real.pi * |x| := by
  sorry

theorem wave_variance (x : ℝ) :
    1 - (wave x).re ≤ (2 * Real.pi * x)^2 / 2 := by
  sorry

theorem wave_taylor (x : ℝ) :
    ‖wave x - (1 + (↑(2 * Real.pi * x) : ℂ) * Complex.I -
      (↑(2 * Real.pi * x) : ℂ)^2 / 2)‖ ≤ 4 * |2 * Real.pi * x|^3 := by
  sorry

end CriticalCensus
