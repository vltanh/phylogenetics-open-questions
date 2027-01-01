module

public import EditRadius.Away
public import EditRadius.MedianSearch
public import EditRadius.Fits
public import EditRadius.Minimum

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem placed_search {I : Type} [Fintype I] {W X : Word} {A : Finset ℕ} {T : I → Word}
    {r : ℕ} {ss : List Slot} {xs : List ℕ} (opt : minimumSum T X)
    (dist : ∀ i, lev (T i) X ≤ r) (insideT : ∀ i, inside A (T i))
    (close : ∀ i, lev W (T i) ≤ 2*r) (mem : ss ∈ templates W T A r)
    (hp : placed W r ∅ 0 ss xs) (h : inst W 0 ss xs = X)
    (guard : guarded W X A r [] 0 ss xs) :
    ∃ Y ∈ medCandidates W T A r, minimumSum T Y := by
  sorry

end EditRadius
