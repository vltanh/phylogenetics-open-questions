module

public import EditRadius.Run
public import EditRadius.Address
public import EditRadius.Cuts

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem Track.common {W X T : Word} {r n i j x y k : ℕ}
    (t : Track X T n) (hn : n ≤ r)
    (sx : Stretch W X (edge W r k) (edge W r (k+G r)) x)
    (st : Stretch W T i j y) (hj : j ≤ W.length)
    (dx : edge W r k ≤ x+r ∧ x ≤ edge W r k+r) (dy : i ≤ y+2*r ∧ y ≤ i+2*r)
    (lo : i ≤ edge W r k) (hi : edge W r (k+G r) ≤ j)
    (hk : k+G r ≤ finalSeg W r+1) :
    ∃ a, edge W r k ≤ a ∧ a ≤ edge W r (k+G r) ∧
      t.f (x+(a-edge W r k)) = y+(a-i) := by
  sorry

end EditRadius
