module

public import GraphPruning.TableDefs

@[expose] public noncomputable section

namespace GraphPruning
open Finset

variable {X Y : Type*} [Fintype X] [Fintype Y]

def marginal (w : Y → X → ℝ) (v : X → ℝ) (y : Y) :=
  ∑ x, w y x * v x

/-- Grouping by live carrier totals takes the full matrix to the carrier matrix. -/
def intertwines (C : ClockTable X) (A : ClockTable Y) (w : Y → X → ℝ) : Prop :=
  C.rate = A.rate ∧ ∀ y x, (∑ j, w y j * C.row j x) = ∑ i, A.row y i * w i x

def childLaw {I J K : Type*} [Fintype I] [Fintype J] [DecidableEq K]
    (pick : I → ℝ) (maps : I → J → K) (old : J → ℝ) (k : K) :=
  ∑ i, pick i * ∑ j, if maps i j = k then old j else 0

end GraphPruning
