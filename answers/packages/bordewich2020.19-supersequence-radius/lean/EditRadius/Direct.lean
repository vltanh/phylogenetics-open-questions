module

public import EditRadius.Certificate

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem exact_extremes (f : List Word) (m M : ℕ)
    (bounds : ∀ w ∈ f, m ≤ w.length ∧ w.length ≤ M)
    (lo : ∃ w ∈ f, w.length = m) (hi : ∃ w ∈ f, w.length = M) :
    Insertion.shortestLength f = m ∧ (Insertion.anchor f).length = M := by
  sorry

theorem insertion_obstruction (f : List Word) (m M L : ℕ)
    (bounds : ∀ w ∈ f, m ≤ w.length ∧ w.length ≤ M)
    (lo : ∃ w ∈ f, w.length = m) (hi : ∃ w ∈ f, w.length = M) (fit : M ≤ L)
    (no : ¬ ∃ X : Word, X.length ≤ L ∧ ∀ w ∈ f, w.Sublist X) :
    ∃ g : List Word, g.Sublist f ∧ (¬ ∃ X : Word, X.length ≤ L ∧ ∀ w ∈ g, w.Sublist X) ∧
      g.length ≤ 1 + ((List.range (L-M+1)).map fun i => (L-m+1)^i).sum := by
  sorry

end EditRadius
