module

public import EditRadius.Space
public import EditRadius.Starts
public import EditRadius.MedianSearch
public import EditRadius.Minimum

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem median_nodes {I : Type} [Fintype I] (T : I → Word) (A : Finset ℕ) (i₀ : I) (d : ℕ)
    (insideT : ∀ i, inside A (T i)) (diam : ∀ i j, lev (T i) (T j) ≤ d) :
    (medCandidates (T i₀) T A (2*d)).card ≤ medWork (T i₀) T A (2*d) ∧
    medWork (T i₀) T A (2*d) ≤ medBound (2*d) A.card := by
  sorry

end EditRadius
