module

public import ContinuousLikelihood.Model

@[expose] public noncomputable section

namespace ContinuousLikelihood

/-- Connected pairs on the two sides suffice to force a split. -/
theorem linked_split {n : ℕ} (T : Sides n) (A : Side n) (E F : Link n)
    (hT : compatible T) (hi : internal A) (hE : linked A E) (hF : linked Aᶜ F)
    (hall : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ Aᶜ, ∀ d ∈ Aᶜ, a ≠ b → c ≠ d →
      E a b → F c d → displays T a b c d) :
    A ∈ T := by
  sorry

end ContinuousLikelihood
