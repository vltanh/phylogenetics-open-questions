module

public import CriticalCensus.Coordinates

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem cell_geometry {d : ℕ} (L : Frame d) :
    MeasurableSet (shape L) ∧ Bornology.IsBounded (shape L) ∧ 0 < volume.real (shape L) ∧
    ∀ u : Vec d, (∫ z in shape L, dotProduct u z) = 0 := by
  sorry

end CriticalCensus
