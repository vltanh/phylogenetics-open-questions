module

public import EditRadius.Bookends

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem legal_sublist {i j : ℕ} {s t : List Event} {A : Finset ℕ}
    (sub : s.Sublist t) (ht : legal j A i t) : legal j A i s := by
  sorry

theorem subscript {W : Word} {i j : ℕ} {s t : List Event} {A : Finset ℕ}
    (hi : i ≤ j) (hj : j ≤ W.length) (sub : s.Sublist t) (ht : legal j A i t) :
    lev (part W i j s) (part W i j t) + s.length ≤ t.length := by
  sorry

theorem sub_cost {W : Word} {s t : List Event} {A : Finset ℕ}
    (sub : s.Sublist t) (ht : legal W.length A 0 t) :
    lev (write 0 W s) (write 0 W t) + s.length ≤ t.length := by
  sorry

theorem sub_opt {W : Word} {s t : List Event} {A : Finset ℕ}
    (sub : s.Sublist t) (ht : legal W.length A 0 t)
    (opt : t.length = lev W (write 0 W t)) : s.length = lev W (write 0 W s) := by
  sorry

end EditRadius
