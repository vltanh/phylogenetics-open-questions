module

public import CriticalCensus.Expect
public import CriticalCensus.Phases

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem phase_dispersion {α : Type} (P : FinLaw α) (f : α → ℂ)
    (hf : ∀ x, ‖f x‖ = 1) :
    P.avg (fun x => ‖f x - P.cavg f‖^2) = 1 - ‖P.cavg f‖^2 := by
  sorry

theorem two_atoms {α : Type} (P : FinLaw α) {x y : α} (hx : x ∈ P.support)
    (hy : y ∈ P.support) (f : α → ℂ) (hf : ∀ z, ‖f z‖ = 1) :
    ‖f x - f y‖^2 ≤ (2 / P.weight x + 2 / P.weight y) * (1 - ‖P.cavg f‖^2) := by
  sorry

end CriticalCensus
