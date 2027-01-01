module

public import CriticalCensus.Subnetwork

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem closed_class_exists {q : ℕ} {M : Channel q} (hq : 0 < q) (hM : Stochastic M) :
    ∃ (d : ℕ) (e : Fin (d+1) ↪ Fin q), Closed M (Set.range e) ∧
      IrreducibleChannel (restricted M e) := by
  sorry

end CriticalCensus
