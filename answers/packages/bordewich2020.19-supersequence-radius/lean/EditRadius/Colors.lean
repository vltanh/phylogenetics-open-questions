module

public import EditRadius.Reduce
public import EditRadius.Pinning

@[expose] public noncomputable section

namespace EditRadius

open Finset

def ink (d : Duo) := repaint d.1 d.2
def painted (v : List Duo) := v.map ink

theorem position_bounds {W : Word} {A : Finset ℕ} {v : List Duo}
    (hs : legal W.length A 0 (lefts v)) (ht : legal W.length A 0 (rights v)) :
    ∀ d ∈ v, d.1.pos ≤ W.length ∧ d.2.pos ≤ W.length := by
  sorry

theorem paint_all {W : Word} {A : Finset ℕ} {r : ℕ} {v : List Duo} {z : List Event}
    (ok : coupled W r z v) (fix : fixedSegments W r v)
    (hs : legal W.length A 0 (lefts v)) (ht : legal W.length A 0 (rights v))
    (hz : legal W.length A 0 z) (sz : z.length ≤ 2*r)
    (size : v.length ≤ r) (d : lev (write 0 W (lefts v)) (write 0 W z) ≤ r) :
    legal W.length A 0 (painted v) ∧
    lev (write 0 W (painted v)) (write 0 W z) ≤ lev (write 0 W (lefts v)) (write 0 W z) := by
  sorry

end EditRadius
