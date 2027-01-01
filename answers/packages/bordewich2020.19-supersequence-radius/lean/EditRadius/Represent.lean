module

public import EditRadius.Prune

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem disjoint_reps {I K : Type} [DecidableEq K] (F : Finset I) (L : I → Finset K)
    (b d : ℕ) (size : ∀ i ∈ F, (L i).card ≤ b) :
    ∃ S ⊆ F, S.card ≤ (1+b*d)^b ∧ ∀ Q : Finset K, Q.card ≤ d →
      (∃ i ∈ F, Disjoint (L i) Q) → ∃ j ∈ S, Disjoint (L j) Q := by
  sorry

end EditRadius
