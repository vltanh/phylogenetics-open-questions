module

public import CriticalCensus.Envelope

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem integrated_error {d : ℕ} {c B : ℝ} (hd : 0 < d) (hc : 0 < c)
    {f g : Vec d → ℂ} (hf : Integrable f) (hg : Integrable g)
    (h : ∀ t, ‖f t - g t‖ ≤ B * envelope c t) :
    ‖(∫ t, f t) - ∫ t, g t‖ ≤ B * ∫ t : Vec d, envelope c t := by
  sorry

end CriticalCensus
