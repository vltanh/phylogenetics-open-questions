module

public import EditRadius.Bookends

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem clear_copy {W : Word} {A : Finset ℕ} {z : List Event} {i j : ℕ}
    (h : i ≤ j) (hw : j ≤ W.length) (hz : legal W.length A 0 z)
    (he : ∀ e ∈ z, e.pos < i ∨ j ≤ e.pos) :
    ∃ y, Stretch W (write 0 W z) i j y ∧ i ≤ y+z.length ∧ y ≤ i+z.length ∧
      (i = 0 → y = 0) ∧
      (j = W.length → (∀ e ∈ z, e.pos < i) → y+(j-i) = (write 0 W z).length) := by
  sorry

end EditRadius
