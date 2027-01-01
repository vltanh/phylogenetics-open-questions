module

public import CriticalCensus.Mixing

@[expose] public noncomputable section

namespace CriticalCensus

theorem reduced_spectrum {d b : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    (hb : 2 ≤ b) (hM : Stochastic M) (hp : Primitive M) (hπ : Stationary M π) :
    (Below b M → spectralBound (dual b M)) ∧
    (AtBoundary b M → Critical (dual b M)) := by
  sorry

end CriticalCensus
