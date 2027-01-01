module

public import EditRadius.Realize
public import EditRadius.Eligible
public import EditRadius.Alphabet
public import EditRadius.Cover
public import EditRadius.MedCost

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem find_median {I : Type} [Fintype I] (T : I → Word) (A : Finset ℕ) (i₀ : I) (d : ℕ)
    (ha : A.Nonempty) (insideT : ∀ i, inside A (T i))
    (diam : ∀ i j, lev (T i) (T j) ≤ d) :
    ∃ X ∈ medCandidates (T i₀) T A (2*d), inside A X ∧ minimumSum T X := by
  sorry

end EditRadius
