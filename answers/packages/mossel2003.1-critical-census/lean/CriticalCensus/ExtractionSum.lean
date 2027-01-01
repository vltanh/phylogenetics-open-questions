module

public import CriticalCensus.Extraction

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem extract_probability {d : ℕ} {L : Frame d} {r : ℝ} (hr : 0 < r)
    {u : Vec d} (hu : onGrid L u) {P : Block d}
    (hp : ∀ y ∈ P.support, onGrid L (realPoint (projected y))) :
    let f := fun t => P.cavg (fun y => mode L r u (realPoint (projected y)) t)
    IntegrableOn f (window d r) ∧
    (∫ t in window d r, f t) = ((r^d * coefficient P u : ℝ) : ℂ) := by
  sorry

end CriticalCensus
