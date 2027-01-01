module

public import CriticalCensus.Survival

@[expose] public noncomputable section

namespace CriticalCensus

theorem extinction_criterion {q : ℕ} {b : ℕ} {M : Channel q} {R : Set (Fin q)}
    (hb : 2 ≤ b) (hM : Stochastic M) (hR : Closed M R) :
    Extinct b M R ↔ ¬ Expanding b M R := by
  sorry

end CriticalCensus
