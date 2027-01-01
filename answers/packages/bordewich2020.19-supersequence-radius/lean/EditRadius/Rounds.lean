module

public import EditRadius.Types

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem repeat_sample {I : Type} (T : I → Word) (b : I → ℕ) (C : ℕ)
    (one : ∀ F : Finset I, ∃ S ⊆ F, S.card ≤ C ∧ ∀ X, (∀ i ∈ S, lev (T i) X ≤ b i) →
      ∀ i ∈ F, lev (T i) X ≤ b i) (F : Finset I) (m : ℕ) :
    ∃ S ⊆ F, S.card ≤ m*C ∧ ∀ X, m ≤ (violations T b X S).card ∨
      violations T b X S = violations T b X F := by
  sorry

end EditRadius
