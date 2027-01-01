module

public import CriticalCensus.Boundary

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem erasure_threshold {b : ℕ} (hb : 2 ≤ b) :
    Below b (erasure (1 / Real.sqrt b)) ∧ AtBoundary b (erasure (1 / Real.sqrt b)) ∧
    Stochastic (erasure (1 / Real.sqrt b)) ∧
    ¬ Forgets b (erasure (1 / Real.sqrt b)) Set.univ := by
  sorry

end CriticalCensus
