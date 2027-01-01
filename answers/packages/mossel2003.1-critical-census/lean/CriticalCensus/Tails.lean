module

public import CriticalCensus.Defs

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem cutoff {d : ℕ} {p q : Vec d → ℝ} (hp : ∀ z, 0 ≤ p z) (hq : ∀ z, 0 ≤ q z)
    (ip : Integrable p) (iq : Integrable q) {x : Vec d} {R E : ℝ}
    (hR : 1 ≤ R) (hE : ∀ z, |p z - q z| ≤ E)
    (ip₄ : Integrable (fun z => ‖z-x‖^4 * p z))
    (iq₄ : Integrable (fun z => ‖z-x‖^4 * q z)) :
    Integrable (weighted p q x) ∧
      (∫ z, weighted p q x z) ≤
        2 * 2^d * R^(d+2) * E + 2 / R^2 *
          ((∫ z, ‖z-x‖^4 * p z) + ∫ z, ‖z-x‖^4 * q z) := by
  sorry

end CriticalCensus
