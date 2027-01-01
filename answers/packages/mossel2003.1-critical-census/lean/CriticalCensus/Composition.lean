module

public import CriticalCensus.Mass
public import CriticalCensus.Squares

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem compose_average {d : ℕ} {U V G : Channel d} (T : Channel d) (hd : 0 < d)
    (hU : U.PosDef) (hV : V.PosDef) (hG : G.PosDef) (e : G = V + T * U * T.transpose)
    (f : Vec d → ℝ) (hf : box f) (hm : Measurable f) (x : Vec d) :
    average U (fun y => average V f (T.mulVec y)) x = average G f (T.mulVec x) := by
  sorry

end CriticalCensus
