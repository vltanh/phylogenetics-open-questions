module

public import CriticalCensus.Reach

@[expose] public noncomputable section

namespace CriticalCensus

theorem pure_reachable {d b L : ℕ} {M : Channel (d+1)} (hM : Stochastic M)
    (hpow : ∀ i j, 0 < (M ^ L) i j) (n : ℕ) (hn : L ≤ n) (i j : Fin (d+1)) :
    reachableList b M n [i] (List.replicate (b^n) j) := by
  sorry

end CriticalCensus
