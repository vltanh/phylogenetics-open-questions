module

public import CriticalCensus.Defs

@[expose] public noncomputable section

namespace CriticalCensus

theorem transient_eigenvector {q b : ℕ} {M : Channel q} {R : Set (Fin q)}
    (hM : Stochastic M) (hs : ¬ spectralBound (transientMatrix b M R)) :
    Expanding b M R := by
  sorry

end CriticalCensus
