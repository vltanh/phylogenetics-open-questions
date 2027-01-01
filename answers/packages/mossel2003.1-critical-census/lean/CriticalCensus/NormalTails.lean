module

public import CriticalCensus.Density
public import CriticalCensus.Envelope

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem normal_moments {d : ℕ} {V : Channel d} (hd : 0 < d) (hV : V.PosDef) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Vec d,
      Integrable (fun z => (1 + ‖z-x‖^2) * density V (z-x)) ∧
      (∫ z, (1 + ‖z-x‖^2) * density V (z-x)) ≤ C ∧
      Integrable (fun z => ‖z-x‖^4 * density V (z-x)) ∧
      (∫ z, ‖z-x‖^4 * density V (z-x)) ≤ C := by
  sorry

end CriticalCensus
