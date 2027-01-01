module

public import CriticalCensus.Restriction
public import CriticalCensus.Separation
public import CriticalCensus.Application
public import CriticalCensus.Transient

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem census_classification {q d b : ℕ} {M : Channel q} {e : Fin (d+1) ↪ Fin q}
    (hb : 2 ≤ b) (hM : Stochastic M) (hR : Closed M (Set.range e))
    (hi : IrreducibleChannel (restricted M e)) (hCLT : FixedLatticeLimit d) :
    Forgets b M Set.univ ↔ Below b (restricted M e) ∧
      spectralBound (transientMatrix b M (Set.range e)) := by
  sorry

end CriticalCensus
