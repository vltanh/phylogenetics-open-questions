module

public import CriticalCensus.Survival

@[expose] public noncomputable section

namespace CriticalCensus

theorem census_reduction {q : ℕ} {b : ℕ} {M : Channel q} {R : Set (Fin q)}
    (hM : Stochastic M) (hne : R.Nonempty) (hR : Closed M R)
    (hF : Forgets b M R) :
    Forgets b M Set.univ ↔ Extinct b M R := by
  sorry

end CriticalCensus
