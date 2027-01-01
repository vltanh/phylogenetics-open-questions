module

public import CriticalCensus.TileMoments
public import CriticalCensus.CellDecoding

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem spread_cells {d b H : ℕ} {F : Family d} {L : Frame d}
    (hb : 2 ≤ b) (hp : independent F b H) (hg : gridded F H L) (π : Vec (d+1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ D ≥ C, CellBounds F b H π (1 / b) D (spread L b π) := by
  sorry

end CriticalCensus
