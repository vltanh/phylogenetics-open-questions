module

public import CriticalCensus.Forest

@[expose] public noncomputable section

namespace CriticalCensus

theorem mixing {q : ℕ} {M : Channel q} {π : Vec q}
    (hM : Stochastic M) (hp : Primitive M) (hs : Stationary M π) :
    ∃ A α : ℝ, 0 < A ∧ 0 < α ∧ α < 1 ∧
      ∀ (n : ℕ) i a, |(M ^ n) i a - π a| ≤ A * α ^ n := by
  sorry

end CriticalCensus
