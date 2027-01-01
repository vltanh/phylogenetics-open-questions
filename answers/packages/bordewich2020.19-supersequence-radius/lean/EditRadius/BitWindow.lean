module

public import EditRadius.Binary

@[expose] public noncomputable section

namespace EditRadius

open Finset

def hasBit (r a : ℕ) (X : Word) := ∃ j, a+r ≤ j ∧ j ≤ a+3*r ∧ X[j]? = some 1

theorem hasBit_iff {r a u : ℕ} {X : Word} {b : Bool} (left : a ≤ u+r)
    (right : u ≤ a+r) (copy : sl X u (u+(4*r+1)) = panel r b) :
    hasBit r a X ↔ b = true := by
  sorry

end EditRadius
