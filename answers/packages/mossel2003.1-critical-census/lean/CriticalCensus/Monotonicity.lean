module

public import CriticalCensus.ProductLaw
public import CriticalCensus.Atomic

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem census_antitone {q : ℕ} {M : Channel (q+1)} (hM : Stochastic M)
    (b : ℕ) (i j : Fin (q+1)) : Antitone (fun n => distance b M n i j) := by
  sorry

end CriticalCensus
