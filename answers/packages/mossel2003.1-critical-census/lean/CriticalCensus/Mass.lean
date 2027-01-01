module

public import CriticalCensus.Density

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem average_box {d : ℕ} {V : Channel d} (hd : 0 < d) (hV : V.PosDef)
    {f : Vec d → ℝ} (hf : box f) (hm : Measurable f) : box (average V f) := by
  sorry

theorem average_average {d : ℕ} {U V : Channel d} (hd : 0 < d)
    (hU : U.PosDef) (hV : V.PosDef) (T : Channel d)
    (f : Vec d → ℝ) (hf : box f) (hm : Measurable f) (a : Vec d) :
    average U (fun y => average V f (T.mulVec y)) a =
    ∫ z, f z * ∫ u, density U u * density V (z - T.mulVec a - T.mulVec u) := by
  sorry

end CriticalCensus
