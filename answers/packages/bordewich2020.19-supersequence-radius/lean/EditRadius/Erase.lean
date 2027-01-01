module

public import EditRadius.OutsideCuts
public import EditRadius.Subscript

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem erase_span {W : Word} {A : Finset ℕ} {l m u z : List Event} {r a b : ℕ}
    (hs : legal W.length A 0 (l++m++u)) (hz : legal W.length A 0 z) (sz : z.length ≤ 2*r)
    (ab : a ≤ b) (last : b ≤ finalSeg W r)
    (left : ∀ e ∈ l, seg W r e.pos + G r < a)
    (mid : ∀ e ∈ m, a ≤ seg W r e.pos ∧ seg W r e.pos ≤ b)
    (right : ∀ e ∈ u, b + G r < seg W r e.pos)
    (away : ∀ e ∈ z, seg W r e.pos + G r < a ∨ b + G r < seg W r e.pos)
    (opt : (l++m++u).length = lev W (write 0 W (l++m++u)))
    (size : (l++m++u).length ≤ r) (d : lev (write 0 W (l++m++u)) (write 0 W z) ≤ r) :
    lev (write 0 W (l++u)) (write 0 W z) + m.length ≤
    lev (write 0 W (l++m++u)) (write 0 W z) := by
  sorry

end EditRadius
