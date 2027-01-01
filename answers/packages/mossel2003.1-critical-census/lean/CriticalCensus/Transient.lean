module

public import CriticalCensus.Expansion
public import CriticalCensus.Modulus
public import CriticalCensus.Boundary

@[expose] public noncomputable section

namespace CriticalCensus

theorem transient_threshold {q : ℕ} {b : ℕ} {M : Channel q} {R : Set (Fin q)}
    (hb : 2 ≤ b) (hM : Stochastic M) (hne : R.Nonempty) (hR : Closed M R)
    (hF : Forgets b M R) :
    Forgets b M Set.univ ↔ spectralBound (transientMatrix b M R) := by
  sorry

end CriticalCensus
