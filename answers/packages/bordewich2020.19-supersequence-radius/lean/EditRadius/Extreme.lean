module

public import EditRadius.Distance

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem extreme_weights (E p l : ℕ) (hp : 0 < p) (g : Count E → ℕ)
    (hg : g 0 = l) :
    ∃ w, sideLaw p l g w := by
  sorry

end EditRadius
