module

public import EditRadius.Distance

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem adjacent_weights (E p l : ℕ) (hp : 0 < p) (hl : l ≤ p*E) :
    ∃ w : Count E → ℕ, mass w = p ∧
      ∀ c : Count E, bill w (sep p c) = p * Nat.dist (p*c.val) l := by
  sorry

end EditRadius
