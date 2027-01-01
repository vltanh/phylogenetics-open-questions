module

public import CriticalCensus.Projection
public import CriticalCensus.Phases

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem gaussian_character {d : ℕ} {H : Channel d} (hd : 0 < d)
    (hH : H.PosDef) (w : Vec d) :
    (∫ t, (bell H t : ℂ) * Complex.exp ((↑(dotProduct w t) : ℂ) * Complex.I)) =
      ((∫ t, bell H t : ℝ) : ℂ) * (Real.exp (-form H w / 2) : ℂ) := by
  sorry

end CriticalCensus
