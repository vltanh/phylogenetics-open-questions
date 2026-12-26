module

public import HDPermutation.Dynamic

@[expose] public section

open scoped Classical

namespace HDPermutation

open scoped BigOperators

/-- Adding a fixed site-class tag multiplies the number of possible column types.
Only the types actually present need be stored in the algorithm. -/
theorem tagged_column_type_card {S : Type*} [Fintype S] (r : ℕ) :
    Fintype.card (S × (Fin r → Letter)) = Fintype.card S * 4 ^ r := by
  rw [Fintype.card_prod, column_type_card]

/-- The finite candidate set of a type transition at every bounded state.
Memoization needs no more such candidates than this cardinality. -/
theorem candidate_transition_card {C : Type*} [Fintype C] (m : C → ℕ) (r : ℕ) :
    Fintype.card (C × (((c : C) → Fin (m c + 1)) × (Fin r → Memory))) =
      Fintype.card C * ((∏ c, (m c + 1)) * 3 ^ r) := by
  rw [Fintype.card_prod, state_box_card]

end HDPermutation
