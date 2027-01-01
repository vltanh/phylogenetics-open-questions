module

public import CriticalCensus.Density
public import CriticalCensus.Shift

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

def weightedScore {d : ℕ} (V : Channel d) (x a z : Vec d) : ℝ :=
  density V (z-x) * dotProduct a (V⁻¹.mulVec (z-x))

theorem score_moments {d : ℕ} {V : Channel d} (hd : 0 < d) (hV : V.PosDef)
    (x a : Vec d) :
    Integrable (weightedScore V x a) ∧ (∫ z, weightedScore V x a z) = 0 := by
  sorry

end CriticalCensus
