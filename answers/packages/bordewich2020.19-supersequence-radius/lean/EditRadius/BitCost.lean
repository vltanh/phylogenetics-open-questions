module

public import EditRadius.Binary

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem bit_cost (r : ℕ) (v w : Bits r) (h : w ≠ v) :
    lev (binary r w) (binary r (fun j => !(v j))) ≤ r := by
  sorry

end EditRadius
