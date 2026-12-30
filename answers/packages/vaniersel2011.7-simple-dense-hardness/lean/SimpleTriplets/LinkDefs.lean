module

public import SimpleTriplets.CellDefs
import all SimpleTriplets.Defs

@[expose] public section

namespace SimpleTriplets
open Finset

/-- A symmetric edge labeling constant on the edges of each disputed triple. -/
structure Aligned (H : Finset Taxa) (f : ℕ → ℕ → Bool) : Prop where
  sym : ∀ x y, f x y = f y x
  same : ∀ x y z : ℕ, ({x,y,z} : Taxa) ∈ H → f x y = f x z ∧ f x z = f y z

end SimpleTriplets
