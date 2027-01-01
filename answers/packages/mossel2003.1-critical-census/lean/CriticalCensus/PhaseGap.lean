module

public import CriticalCensus.CenterBlock
public import CriticalCensus.Dispersion
public import CriticalCensus.WaveBounds

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem phase_gap {d : ℕ} {S : Set (Fin d → ℤ)} {L : Frame d} {s : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hl : latticeFrame S L) (hz : 0 ∈ S)
    {P : Block d} (hP : ∀ v ∈ S, ∃ y ∈ P.support, v = projected y) :
    ∃ K : ℝ, 0 < K ∧ ∀ t, inDomain s t →
      ‖t‖^2 ≤ K * (1 - ‖phi L s P t‖^2) := by
  sorry

end CriticalCensus
