module

public import CriticalCensus.Tails
public import CriticalCensus.UnitMass
public import CriticalCensus.NormalTails

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem weighted_error {d : ℕ} {V : Channel d} (hd : 0 < d) (hV : V.PosDef)
    {K C : ℝ} (hK : 0 < K) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ x : Vec d, ∀ p : Vec d → ℝ, (∀ z, 0 ≤ p z) →
      Integrable p → (∫ z, p z) = 1 →
      Integrable (fun z => ‖z-x‖^4 * p z) → (∫ z, ‖z-x‖^4 * p z) ≤ C →
      ∀ R E : ℝ, 1 ≤ R → 0 ≤ E → (∀ z, |p z - K * density V (z-x)| ≤ E) →
      let w := weighted p (fun z => density V (z-x)) x
      Integrable w ∧ (∫ z, w z) ≤ D * (R^(d+2) * E + 1/R^2) := by
  sorry

end CriticalCensus
