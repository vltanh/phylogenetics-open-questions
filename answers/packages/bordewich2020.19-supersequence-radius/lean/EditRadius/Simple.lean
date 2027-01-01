module

public import EditRadius.Discard

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem pair_count (k : ℕ) : (pairsOf k).card = k.choose 2 := by
  sorry

theorem clique_iff (k : ℕ) (V : Finset ℕ) (G : Edges)
    (symm : ∀ i j, (i,j) ∈ G → (j,i) ∈ G)
    (irref : ∀ i, (i,i) ∉ G) :
    picked k V G ↔
      ∃ S ⊆ V, S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (i,j) ∈ G := by
  sorry

end EditRadius
