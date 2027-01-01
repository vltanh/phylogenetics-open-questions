module

public import HammingPartitions.Minimax

@[expose] public noncomputable section

namespace HammingPartitions

theorem amplify {Θ X A : Type} [Fintype X] [Fintype A] [Nonempty A]
    (G : Θ → X → A → ℝ) (hG : ∀ θ x a, 0 ≤ G θ x a)
    (M : ℕ) (s b : ℝ) (hs : 0 ≤ s) (hb : s ^ M < b)
    (hj : guarantee (parallelGame M G) b) : guarantee G s := by
  sorry

end HammingPartitions
