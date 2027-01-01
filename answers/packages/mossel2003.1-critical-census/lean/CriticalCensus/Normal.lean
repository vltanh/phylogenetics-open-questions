module

public import CriticalCensus.Defs

@[expose] public noncomputable section

namespace CriticalCensus

theorem normal_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t →
      c * min t 1 ≤
        2 * (∫ z : ℝ in Set.Iic (t/2), Real.exp (-(z^2)/2) / Real.sqrt (2 * Real.pi)) - 1 := by
  sorry

end CriticalCensus
