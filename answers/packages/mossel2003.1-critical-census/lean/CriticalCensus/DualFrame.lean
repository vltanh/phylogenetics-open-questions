module

public import CriticalCensus.Coordinates

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

def dualCov {d : ℕ} (L : Frame d) (V : Channel d) : Channel d :=
  let T := LinearMap.toMatrix' L.toLinearMap
  ((2 * Real.pi)^2 • (T * V * T.transpose))⁻¹

theorem frame_forms {d : ℕ} (L : Frame d) {V : Channel d} (hV : V.PosDef) :
    (dualCov L V).PosDef ∧
    (∀ t, form (dualCov L V)⁻¹ t =
      form V ((2 * Real.pi) • (LinearMap.toMatrix' L.toLinearMap).transpose.mulVec t)) ∧
    ∀ z, form (dualCov L V) ((-(2 * Real.pi)) • L z) = form V⁻¹ z := by
  sorry

end CriticalCensus
