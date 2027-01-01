module

public import EditRadius.Packing

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem via_hits {I K : Type} [DecidableEq K] (F : Finset I) (L : I → Finset K)
    (b d : ℕ) (size : ∀ i ∈ F, (L i).card ≤ b+1)
    (U : Finset K) (card : U.card ≤ (b+1)*d) (hit : ∀ i ∈ F, ∃ a ∈ U, a ∈ L i)
    (ih : ∀ (T : Finset I) (M : I → Finset K), (∀ i ∈ T, (M i).card ≤ b) →
      ∃ S ⊆ T, S.card ≤ (1+b*d)^b ∧ ∀ Q : Finset K, Q.card ≤ d →
        (∃ i ∈ T, Disjoint (M i) Q) → ∃ j ∈ S, Disjoint (M j) Q) :
    ∃ S ⊆ F, S.card ≤ (1+(b+1)*d)^(b+1) ∧ ∀ Q : Finset K, Q.card ≤ d →
      (∃ i ∈ F, Disjoint (L i) Q) → ∃ j ∈ S, Disjoint (L j) Q := by
  sorry

end EditRadius
