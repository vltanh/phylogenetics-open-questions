module

public import CriticalCensus.Fourth

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem fourth_bound {d H b h : ℕ} {F : Family d} (hp : independent F b H)
    (hh : H ≤ h) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (xs : Level (d+1)) (P : Block d), describes P F h xs →
      P.avg (fun y => ‖fluctuation s P y‖^4) ≤ (xs.length:ℝ)^2 * C := by
  sorry

end CriticalCensus
