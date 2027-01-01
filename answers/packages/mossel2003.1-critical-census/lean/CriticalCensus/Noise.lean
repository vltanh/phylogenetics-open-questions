module

public import CriticalCensus.Defs

@[expose] public noncomputable section

namespace CriticalCensus

theorem noise_variance {d : ℕ} {M : Channel (d+1)} (π : Vec (d+1))
    (hM : Stochastic M) (v : Vec d) :
    form (innovation M π) v =
      ∑ i, π i * ∑ j, M i j * (lifted v j - M.mulVec (lifted v) i)^2 := by
  sorry

end CriticalCensus
