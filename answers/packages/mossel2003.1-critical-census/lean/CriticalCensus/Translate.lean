module

public import CriticalCensus.Mass
public import CriticalCensus.Score

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem gaussian_remainder {d : ℕ} {V : Channel d} (hd : 0 < d) (hV : V.PosDef)
    (f : Vec d → ℝ) (hf : box f) (hm : Measurable f) (x : Vec d) :
    ∃ u : Vec d, ∀ a, |average V f (x+a) - average V f x - dotProduct u a| ≤
      form V⁻¹ a / 2 := by
  sorry

end CriticalCensus
