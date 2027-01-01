module

public import CriticalCensus.Discrete
public import CriticalCensus.FourierEstimate

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem cell_phase {d : ℕ} {L : Frame d} {r : ℝ} (hr : 0 < r)
    {z y : Vec d} (h : r • (z-y) ∈ shape L) (x t : Vec d) :
    ‖wave (-dotProduct t (L (y-x))) - wave (-dotProduct t (L (z-x)))‖ ≤
      2 * Real.pi * d * ‖t‖ / r := by
  sorry

theorem outside_window {d : ℕ} {r : ℝ} (hr : 0 < r) {t : Vec d}
    (ht : t ∉ window d r) : 1 ≤ 2 * ‖t‖ / r := by
  sorry

end CriticalCensus
