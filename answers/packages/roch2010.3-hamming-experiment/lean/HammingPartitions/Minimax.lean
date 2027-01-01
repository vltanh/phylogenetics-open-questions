module

public import HammingPartitions.Decision

@[expose] public noncomputable section

namespace HammingPartitions

theorem hard_prior {Θ X A : Type} [Fintype X] [Fintype A] [Nonempty A]
    (G : Θ → X → A → ℝ) (s : ℝ) (h : ¬ guarantee G s) :
    ∃ S : Finset Θ, ∃ π : S → ℝ, law π ∧
      ∀ g : X → A, (∑ θ : S, π θ * ∑ x, G θ x (g x)) < s := by
  sorry

end HammingPartitions
