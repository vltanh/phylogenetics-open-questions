module

public import CriticalCensus.Mixing

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem stationary_exists {q : ℕ} {M : Channel q} (hq : 0 < q) (hM : Stochastic M)
    (hi : IrreducibleChannel M) : ∃ π, Stationary M π := by
  sorry

end CriticalCensus
