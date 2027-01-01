module

public import CriticalCensus.Rates

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem integrable_gaussian_poly {d : ℕ} (hd : 0 < d) {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Integrable (fun t : Vec d => ‖t‖^k * Real.exp (-(c * ‖t‖^2))) := by
  sorry

theorem integrable_envelope {d : ℕ} (hd : 0 < d) {c : ℝ} (hc : 0 < c) :
    Integrable (envelope (d := d) c) := by
  sorry

end CriticalCensus
