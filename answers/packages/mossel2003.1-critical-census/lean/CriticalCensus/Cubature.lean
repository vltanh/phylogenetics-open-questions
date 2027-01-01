module

public import CriticalCensus.Coordinates

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem cube_orthogonality {d : ℕ} (k : Fin d → ℤ) :
    (∫ t in cube d, wave (dotProduct t (realPoint k))) = if k = 0 then 1 else 0 := by
  sorry

end CriticalCensus
