module

public import CriticalCensus.Coordinates

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem rounding {d : ℕ} (L : Frame d) (z : Vec d) :
    ∃ a : Vec d, (∃ k : Fin d → ℤ, L a = realPoint k) ∧ z-a ∈ shape L := by
  sorry

theorem unique_cell {d : ℕ} {L : Frame d} {a b z : Vec d}
    (ha : ∃ k : Fin d → ℤ, L a = realPoint k)
    (hb : ∃ k : Fin d → ℤ, L b = realPoint k)
    (hz : z-a ∈ shape L) (hz' : z-b ∈ shape L) : a = b := by
  sorry

end CriticalCensus
