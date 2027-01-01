module

public import CriticalCensus.Mixing
public import CriticalCensus.Moments
public import CriticalCensus.Decay

@[expose] public noncomputable section

namespace CriticalCensus

theorem centered_defects {d b : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    {θ : ℝ} (hb : 2 ≤ b) (hM : Stochastic M) (hp : Primitive M)
    (hs : Stationary M π) (ht : 0 < θ) (ht' : θ < 1) :
    ∃ D : ℝ, 0 < D ∧ Centering b M π θ D := by
  sorry

end CriticalCensus
