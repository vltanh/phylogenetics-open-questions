module

public import EditRadius.Metric
public import EditRadius.Distance

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem matching_distance (code : Letter → ℕ) (inj : Function.Injective code)
    (l m : ℕ) (x y : Text) :
    edit l m x y = lev (spell code l x) (spell code m y) := by
  sorry

end EditRadius
