module

public import CriticalCensus.Rates

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem replace_factors {d : ℕ} {L : Frame d} {a c A : ℝ} {Q : Fin (d+1) → Block d}
    (hc : 0 < c) (hA : 0 < A) (hQ : controlled L a Q c A)
    (xs : Level (d+1)) (w : Vec d) (hw : inDomain a w) :
    ‖(xs.map (fun i => phi L a (Q i) w)).prod -
      (Real.exp (-listRate L a Q xs w) : ℂ)‖ ≤
      xs.length * A * ‖w‖^3 * Real.exp (c * ‖w‖^2) *
        Real.exp (-((xs.length:ℝ) * c * ‖w‖^2)) := by
  sorry

end CriticalCensus
