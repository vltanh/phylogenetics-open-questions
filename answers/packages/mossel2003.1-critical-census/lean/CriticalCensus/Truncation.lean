module

public import CriticalCensus.Forest

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem truncated_mean {q b n : ℕ} {M : Channel q} (hM : Stochastic M)
    (i j : Fin q) (f : Counts q → ℝ) {R : ℝ} (hR : 0 < R) :
    |law b M n i f - law b M n j f| ≤ 2 * R * distance b M n i j +
      (law b M n i (fun c => (f c)^2) + law b M n j (fun c => (f c)^2)) / R := by
  sorry

end CriticalCensus
