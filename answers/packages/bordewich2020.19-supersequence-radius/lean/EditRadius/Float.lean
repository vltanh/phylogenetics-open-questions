module

public import EditRadius.Charge
public import EditRadius.Relocate
public import EditRadius.Translated

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem float_box {W : Word} {A : Finset ℕ} {r a b p i j k d : ℕ} {l m m' u z : List Event}
    (g : Box W r a b p i j) (s : zone W A r i j l m u)
    (g' : Box W r a b p k d) (s' : zone W A r k d l m' u)
    (len : j-i = d-k) (par : List.Forall₂ (parallelAt i k) m m')
    (hz : legal W.length A 0 z) (sz : z.length ≤ 2*r) (away : clearBox r i j z)
    (size : (l++m++u).length ≤ r) (dist : lev (write 0 W (l++m++u)) (write 0 W z) ≤ r) :
    lev (write 0 W (l++m'++u)) (write 0 W z) ≤ lev (write 0 W (l++m++u)) (write 0 W z) := by
  sorry

end EditRadius
