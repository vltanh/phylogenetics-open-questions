module
public import LocationMetric.Passes
@[expose] public noncomputable section
namespace LocationMetric
open scoped ENNReal NNReal
open Finset

def billed {X : Type} [DecidableEq X] (D : X → X → ℝ≥0) (c : ℝ≥0) (x y : X) :=
  if x = y then 0 else D x y + c

def defect {X : Type} [Fintype X] (D : X → X → ℝ≥0) :=
  univ.sup fun x => univ.sup fun y => univ.sup fun z => D x z - (D x y + D y z)

end LocationMetric
