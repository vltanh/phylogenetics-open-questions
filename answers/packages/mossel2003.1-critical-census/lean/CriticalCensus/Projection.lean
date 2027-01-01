module

public import CriticalCensus.Tilt

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory ProbabilityTheory

theorem projection_law {d : ℕ} {V : Channel d} (hd : 0 < d) (hV : V.PosDef)
    {a : Vec d} (ha : a ≠ 0) :
    (gaussianMeasure V).map (projection V a) = gaussianReal 0 1 := by
  sorry

end CriticalCensus
