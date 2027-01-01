module

public import CriticalCensus.Rates
public import CriticalCensus.Decay

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem absorb_error {d b : ℕ} (hb : 2 ≤ b) {D E : ℝ} (hD : 0 < D) (hE : 0 < E) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ (π : Vec (d+1)) (xs : Level (d+1)),
      D * ((((j:ℝ)+1)^2)^(d+2) *
        (E * (1 / scale b j + imbalance π (scale b j) xs)) + 1 / (((j:ℝ)+1)^2)^2)
        ≤ C * residual b π (1 / b) j xs := by
  sorry

end CriticalCensus
