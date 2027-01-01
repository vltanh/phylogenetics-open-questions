module

public import CriticalCensus.Angles
public import CriticalCensus.WaveBounds

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem phi_taylor {d : ℕ} (L : Frame d) (s : ℝ) (P : Block d) :
    ∃ A : ℝ, 0 < A ∧ ∀ t,
      ‖phi L s P t - (1 - (rateForm L s P t : ℂ))‖ ≤ A * ‖t‖^3 := by
  sorry

theorem phi_comparison {d : ℕ} (L : Frame d) {s : ℝ} (hs : 0 < s) (P : Block d) :
    ∃ A : ℝ, 0 < A ∧ ∀ t, inDomain s t →
      ‖phi L s P t - (Real.exp (-rateForm L s P t) : ℂ)‖ ≤ A * ‖t‖^3 := by
  sorry

end CriticalCensus
