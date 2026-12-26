module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Fintype.Pi
@[expose] public noncomputable section
namespace PDCoverage
open Finset

def iid {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C]
    (p : C → ℚ) (f : (I → C) → ℚ) : ℚ :=
  ∑ x : I → C, (∏ i, p (x i)) * f x

end PDCoverage
