module

public import EditRadius.Explore

@[expose] public noncomputable section

namespace EditRadius

open Finset

def packed {I K : Type} [DecidableEq K] (L : I → Finset K) (P : Finset I) :=
  ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (L i) (L j)

theorem choose_pack {I K : Type} [DecidableEq K] (F : Finset I)
    (L : I → Finset K) (d : ℕ) (ne : ∀ i ∈ F, (L i).Nonempty) :
    ∃ P ⊆ F, packed L P ∧ (P.card = d+1 ∨
      P.card ≤ d ∧ ∀ i ∈ F, ∃ a ∈ P.biUnion L, a ∈ L i) := by
  sorry

theorem many_packed {I K : Type} [DecidableEq K] (L : I → Finset K)
    {P : Finset I} (h : packed L P) (Q : Finset K) (sz : Q.card < P.card) :
    ∃ i ∈ P, Disjoint (L i) Q := by
  sorry

end EditRadius
