module

public import CriticalCensus.Coercive
public import CriticalCensus.Noise

@[expose] public noncomputable section

namespace CriticalCensus

theorem visible {d b H : ℕ} {M : Channel (d+1)} {π : Vec (d+1)} (hd : 0 < d)
    (hb : 2 ≤ b) (hM : Stochastic M) (hπ : Stationary M π)
    (hpow : ∀ i j, 0 < (M ^ H) i j) :
    observed (dual b M) (innovation M π) H := by
  sorry

end CriticalCensus
