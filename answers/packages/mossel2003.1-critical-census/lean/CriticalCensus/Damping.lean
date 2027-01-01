module

public import CriticalCensus.PhaseGap
public import CriticalCensus.Angles

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem phi_le_one {d : ℕ} (L : Frame d) (s : ℝ) (P : Block d) (t : Vec d) :
    ‖phi L s P t‖ ≤ 1 := by
  sorry

theorem phi_decay {d : ℕ} {S : Set (Fin d → ℤ)} {L : Frame d} {s : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hl : latticeFrame S L) (hz : 0 ∈ S)
    {P : Block d} (hP : ∀ v ∈ S, ∃ y ∈ P.support, v = projected y) :
    ∃ c : ℝ, 0 < c ∧ ∀ t, inDomain s t →
      ‖phi L s P t‖ ≤ Real.exp (-(c * ‖t‖^2)) ∧ c * ‖t‖^2 ≤ rateForm L s P t := by
  sorry

end CriticalCensus
