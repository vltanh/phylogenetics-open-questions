module

public import CriticalCensus.Defs

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem complete_square {d : ℕ} {U V G : Channel d} (T : Channel d)
    (hU : U.PosDef) (hV : V.PosDef) (hG : G.PosDef) (e : G = V + T * U * T.transpose)
    (w z : Vec d) :
    let y := w + U.mulVec (T.transpose.mulVec (G⁻¹.mulVec z))
    form U⁻¹ y + form V⁻¹ (z - T.mulVec y) =
      form G⁻¹ z + form U⁻¹ w + form V⁻¹ (T.mulVec w) := by
  sorry

end CriticalCensus
