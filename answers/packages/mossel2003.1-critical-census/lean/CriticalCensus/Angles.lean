module

public import CriticalCensus.CenterBlock

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem angle_mean {d : ℕ} (L : Frame d) (s : ℝ) (P : Block d) (t : Vec d) :
    P.avg (angle L s P t) = 0 := by
  sorry

theorem angle_bound {d : ℕ} (L : Frame d) (s : ℝ) (P : Block d) :
    ∃ A : ℝ, 0 < A ∧ ∀ t, ∀ y ∈ P.support,
      |2 * Real.pi * angle L s P t y| ≤ A * ‖t‖ := by
  sorry

theorem rate_bounds {d : ℕ} (L : Frame d) (s : ℝ) (P : Block d) :
    ∃ A : ℝ, 0 < A ∧ ∀ t, 0 ≤ rateForm L s P t ∧ rateForm L s P t ≤ A * ‖t‖^2 := by
  sorry

theorem rate_smul {d : ℕ} (L : Frame d) (s : ℝ) (P : Block d) (a : ℝ) (t : Vec d) :
    rateForm L s P (a • t) = a^2 * rateForm L s P t := by
  sorry

end CriticalCensus
