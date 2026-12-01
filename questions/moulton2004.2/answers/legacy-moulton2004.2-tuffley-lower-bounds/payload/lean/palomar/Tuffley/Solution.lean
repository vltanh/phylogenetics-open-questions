module

public import Tuffley.Main

@[expose] public section

namespace TuffleyChallenge

open Tuffley
variable {α ι : Type*} [Fintype α] {F : ι → Forest α} {R S : Setoid α}

theorem closure_stable (F : ι → Forest α) : Stable F (closure F) :=
  Tuffley.closure_stable F

theorem common_lower_bound_iff :
    HasCommonLowerBound F ↔ ∀ i, closure F ≤ (F i).component :=
  Tuffley.common_lower_bound_iff

theorem canonical_lower_bound (h : ∀ i, closure F ≤ (F i).component) :
    ∀ i, Below (zeroForest (closure F)) (F i) :=
  Tuffley.canonical_lower_bound h

theorem finest_lower_partition {G : Forest α} (h : ∀ i, Below G (F i)) :
    closure F ≤ G.component :=
  Tuffley.finest_lower_partition h

theorem obstruction_iff : ¬ HasCommonLowerBound F ↔
    ∃ i x y, closure F x y ∧ ¬ (F i).component x y :=
  Tuffley.obstruction_iff

theorem terminal_unique (hd : Derived F R) (hs : Stable F R) : R = closure F :=
  Tuffley.terminal_unique hd hs

end TuffleyChallenge
