module

public import EditRadius.Coding

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem all_medians (k : ℕ) (V : Finset ℕ) (G : Edges) (hv : V.Nonempty)
    (X : Word) (opt : minimumSum (inputWords k V G) X) :
    X.length = k+1 ∧ (∀ i, lev X (inputWords k V G i) ≤ k+1) ∧
      ∃ i, lev X (inputWords k V G i) = k+1 := by
  sorry

end EditRadius
