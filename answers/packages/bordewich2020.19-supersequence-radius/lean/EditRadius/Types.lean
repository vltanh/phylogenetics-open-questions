module

public import EditRadius.Represent

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem typed_reps {I K α : Type} [DecidableEq K] [DecidableEq α] (F : Finset I)
    (L : I → Finset K) (p : I → α) (P : Finset α) (b d : ℕ)
    (size : ∀ i ∈ F, (L i).card ≤ b) (types : ∀ i ∈ F, p i ∈ P) :
    ∃ S ⊆ F, S.card ≤ P.card*(1+b*d)^b ∧ ∀ i ∈ F, ∀ Q : Finset K, Q.card ≤ d →
      ∃ j ∈ S, p j = p i ∧ L j ∩ Q ⊆ L i := by
  sorry

end EditRadius
