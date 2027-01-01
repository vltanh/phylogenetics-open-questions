module

public import EditRadius.Universal

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem single_sample {I : Type} (T : I → Word) (b : I → ℕ) (r : ℕ)
    (h : ∀ i, b i ≤ r) (F : Finset I) :
    ∃ S ⊆ F, S.card ≤ sampleBound r ∧ ∀ X, (∀ i ∈ S, lev (T i) X ≤ b i) →
      ∀ i ∈ F, lev (T i) X ≤ b i := by
  sorry

end EditRadius
