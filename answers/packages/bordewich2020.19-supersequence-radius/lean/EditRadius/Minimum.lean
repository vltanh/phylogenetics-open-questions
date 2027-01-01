module

public import EditRadius.Densities
public import EditRadius.Scripts

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem trace_spec {W X : Word} {A : Finset ℕ} (h : inside A X) :
    optimumScript W X A (shortTrace W A X) := by
  sorry

theorem minimum_exists {I : Type} [Fintype I] (T : I → Word) (A : Finset ℕ)
    (ha : A.Nonempty) (insideT : ∀ i, inside A (T i)) :
    ∃ X, inside A X ∧ minimumSum T X := by
  sorry

theorem min_bound {I : Type} [Fintype I] [Nonempty I] {T : I → Word} {X : Word} {d : ℕ}
    (opt : minimumSum T X) (diam : ∀ i j, lev (T i) (T j) ≤ d) :
    ∀ i, lev (T i) X ≤ 2*d := by
  sorry

end EditRadius
