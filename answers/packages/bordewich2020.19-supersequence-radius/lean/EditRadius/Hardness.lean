module

public import EditRadius.Corpus
public import EditRadius.HardRadius

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem clique_median (k : ℕ) (V : Finset ℕ) (G : Edges) (hv : V.Nonempty) :
    picked k V G ↔ ∃ X, ∑ i, lev (inputWords k V G i) X ≤ costBound k V G := by
  sorry

theorem clique_constrained (k : ℕ) (V : Finset ℕ) (G : Edges) (hv : V.Nonempty) :
    picked k V G ↔ ∃ X, (∀ i, lev X (inputWords k V G i) ≤ k+1) ∧
      ∑ i, lev (inputWords k V G i) X ≤ costBound k V G := by
  sorry

theorem clique_outliers (k : ℕ) (V : Finset ℕ) (G : Edges) (hv : V.Nonempty) (hk : 2 ≤ k) :
    picked k V G ↔ ∃ X, (failed (inputWords k V G) (fun _ => k) X).card ≤ omissions k V G := by
  sorry

end EditRadius
