module

public import CriticalCensus.Defs

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem bell_integral {d : ℕ} {V : Channel d} (hd : 0 < d) (hV : V.PosDef) :
    Integrable (bell V) ∧ 0 < ∫ z, bell V z := by
  sorry

theorem density_law {d : ℕ} {V : Channel d} (hd : 0 < d) (hV : V.PosDef) (x : Vec d) :
    (∀ z, 0 ≤ density V (z - x)) ∧ Continuous (density V) ∧
    Integrable (fun z => density V (z - x)) ∧ (∫ z, density V (z - x)) = 1 := by
  sorry

end CriticalCensus
