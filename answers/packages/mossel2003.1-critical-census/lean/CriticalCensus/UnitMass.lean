module

public import CriticalCensus.Defs

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem unit_mass_error {d : ℕ} {p q : Vec d → ℝ} (ip : Integrable p)
    (iq : Integrable q) (hq : ∀ z, 0 ≤ q z) (mp : (∫ z, p z) = 1) (mq : (∫ z, q z) = 1)
    {x : Vec d} {K : ℝ} (iw : Integrable (weighted p (fun z => K * q z) x))
    (iq₂ : Integrable (fun z => (1 + ‖z-x‖^2) * q z)) :
    Integrable (weighted p q x) ∧
    (∫ z, weighted p q x z) ≤
      (1 + ∫ z, (1 + ‖z-x‖^2) * q z) * ∫ z, weighted p (fun z => K * q z) x z := by
  sorry

end CriticalCensus
