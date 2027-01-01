module

public import EditRadius.Family
public import EditRadius.Rounds

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem preserve_counts {I : Type} (T : I → Word) (b : I → ℕ) (r t : ℕ)
    (h : ∀ i, b i ≤ r) (F : Finset I) :
    ∃ S ⊆ F, S.card ≤ (t+1)*sampleBound r ∧ ∀ X,
      min (t+1) (violations T b X S).card = min (t+1) (violations T b X F).card := by
  sorry

end EditRadius
