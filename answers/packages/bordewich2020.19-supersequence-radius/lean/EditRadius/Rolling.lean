module

public import EditRadius.Order

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem stage_stays {W : Word} {A : Finset ℕ} {r : ℕ} {z l : List Event} {v : List Duo}
    (s : Stage W A r z l v) (hz : legal W.length A 0 z) (sz : z.length ≤ 2*r) :
    stays W r z l v := by
  sorry

theorem fixed_segments_cost {W : Word} {A : Finset ℕ} {r : ℕ} {v : List Duo} {z : List Event}
    (ok : coupled W r z v) (fix : fixedSegments W r v)
    (hs : legal W.length A 0 (lefts v)) (ht : legal W.length A 0 (rights v))
    (hz : legal W.length A 0 z) (sz : z.length ≤ 2*r)
    (size : v.length ≤ r) (d : lev (write 0 W (lefts v)) (write 0 W z) ≤ r) :
    lev (write 0 W (rights v)) (write 0 W z) ≤ lev (write 0 W (lefts v)) (write 0 W z) := by
  sorry

end EditRadius
