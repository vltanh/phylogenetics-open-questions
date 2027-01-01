module

public import EditRadius.Sizes

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem reach {κ : Type} [DecidableEq κ] (moves : Finset κ → Finset κ)
    (K : Finset κ) (ok : Finset κ → Prop) (d : ℕ) (bound : K.card ≤ d)
    (progress : ∀ J ⊆ K, ok J ∨ ∃ a ∈ moves J, a ∈ K ∧ a ∉ J) :
    ∃ J ∈ visits moves d ∅, ok J := by
  sorry

theorem visits_bound {κ : Type} [DecidableEq κ] (moves : Finset κ → Finset κ)
    (B : ℕ) (arity : ∀ J, (moves J).card ≤ B) (d : ℕ) (J : Finset κ) :
    (visits moves d J).card ≤ (B+1)^d := by
  sorry

theorem codes_iff (α : Type) [Fintype α] [DecidableEq α] (d : ℕ) (xs : List α) :
    xs ∈ codes α d ↔ xs.length ≤ d := by
  sorry

theorem codes_bound (α : Type) [Fintype α] [DecidableEq α] (d : ℕ) :
    (codes α d).card ≤ (Fintype.card α + 1)^d := by
  sorry

end EditRadius
