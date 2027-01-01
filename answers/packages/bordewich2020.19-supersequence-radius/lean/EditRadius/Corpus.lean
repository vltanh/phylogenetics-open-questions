module

public import EditRadius.Coding
public import EditRadius.Simple

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem budget_fits (k : ℕ) (V : Finset ℕ) (G : Edges) (hv : V.Nonempty) :
    enoughRows k V G ≤ (instanceRows k V G).card := by
  sorry

theorem hard_shape (k : ℕ) (V : Finset ℕ) (G : Edges) (hk : 2 ≤ k) :
    Function.Injective (inputWords k V G) ∧ (∀ i, (inputWords k V G i).length = k+1) ∧
    (∀ i j, lev (inputWords k V G i) (inputWords k V G j) ≤ k+1) ∧
    ∃ i j, lev (inputWords k V G i) (inputWords k V G j) = k+1 := by
  sorry

end EditRadius
