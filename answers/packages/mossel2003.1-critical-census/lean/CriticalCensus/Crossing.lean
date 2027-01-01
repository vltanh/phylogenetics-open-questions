module

public import CriticalCensus.Tilt
public import CriticalCensus.Mass

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory ProbabilityTheory

def crossing {d : ℕ} (V : Channel d) (x y z : Vec d) : ℝ :=
  if projection V (x-y) (z-y) ≤ Real.sqrt (form V⁻¹ (x-y)) / 2 then 1 else 0

theorem crossing_optimal {d : ℕ} {V : Channel d} (hd : 0 < d) (hV : V.PosDef)
    (x y : Vec d) :
    box (crossing V x y) ∧ Measurable (crossing V x y) ∧
    ∀ f, box f → Measurable f →
      |average V f x - average V f y| ≤
        average V (crossing V x y) y - average V (crossing V x y) x := by
  sorry

end CriticalCensus
