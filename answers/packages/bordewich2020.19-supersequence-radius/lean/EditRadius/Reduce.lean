module

public import EditRadius.PrivateBlock
public import EditRadius.Erase

@[expose] public noncomputable section

namespace EditRadius

open Finset

def lefts (v : List Duo) := v.map Prod.fst
def rights (v : List Duo) := v.map Prod.snd

def fixedSegments (W : Word) (r : ℕ) (v : List Duo) :=
  ∀ d ∈ v, tile W r d.1 = tile W r d.2

theorem coupled_sub {W : Word} {r : ℕ} {u v : List Duo} {z : List Event}
    (ok : coupled W r z v) (sub : u.Sublist v) : coupled W r z u := by
  sorry

theorem reduce_segments {W : Word} {A : Finset ℕ} {r : ℕ} {v : List Duo} {z : List Event}
    (ok : coupled W r z v) (hs : legal W.length A 0 (lefts v))
    (hz : legal W.length A 0 z) (sz : z.length ≤ 2*r)
    (opt : v.length = lev W (write 0 W (lefts v)))
    (size : v.length ≤ r) (d : lev (write 0 W (lefts v)) (write 0 W z) ≤ r) :
    ∃ w : List Duo, w.Sublist v ∧ fixedSegments W r w ∧
      lev (write 0 W (lefts w)) (write 0 W z) + v.length ≤
      lev (write 0 W (lefts v)) (write 0 W z) + w.length := by
  sorry

end EditRadius
