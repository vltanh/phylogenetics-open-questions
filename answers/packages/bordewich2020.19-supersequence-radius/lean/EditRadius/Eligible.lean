module

public import EditRadius.Far
public import EditRadius.Minimum

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem median_segments {I : Type} [Fintype I] [Nonempty I] {W X : Word} {T : I → Word}
    {A : Finset ℕ} {r : ℕ} {s : List Event} {z : I → List Event}
    (opt : minimumSum T X) (dist : ∀ i, lev (T i) X ≤ r)
    (hs : optimumScript W X A s) (size : s.length ≤ r)
    (hz : ∀ i, optimumScript W (T i) A (z i)) (sz : ∀ i, (z i).length ≤ 2*r) :
    ∀ e ∈ s, seg W r e.pos ∈ eligibleSegments W r z := by
  sorry

end EditRadius
