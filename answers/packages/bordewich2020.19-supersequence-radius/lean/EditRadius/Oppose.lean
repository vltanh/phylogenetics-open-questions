module

public import EditRadius.BitWindow

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem opposite (r : ℕ) (X : Word) : ∃ v : Bits r, r < lev (binary r v) X := by
  sorry

end EditRadius
