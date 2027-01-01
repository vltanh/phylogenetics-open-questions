module

public import CriticalCensus.BranchSignal
public import CriticalCensus.BranchVariance
public import CriticalCensus.Energy

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem block_covariance {d b : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    (hb : 2 ≤ b) (hM : Stochastic M) (hπ : Stationary M π) (h : ℕ) (u : Vec d) :
    (∑ i, π i * variance (forest b M) b π h u i) =
      form (gramian (dual b M) (innovation M π) h) u := by
  sorry

end CriticalCensus
