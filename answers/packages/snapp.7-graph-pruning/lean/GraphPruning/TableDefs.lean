module

public import GraphPruning.Defs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public noncomputable section

namespace GraphPruning
open Finset

/-- The nonnegative part B of a finite truncation of the generator B - c I. -/
structure ClockTable (X : Type*) where
  rate : ℝ
  nonneg : 0 ≤ rate
  row : X → X → ℝ
  positive : ∀ i j, 0 ≤ row i j

variable {X : Type*} [Fintype X] (C : ClockTable X)

def applyTable (v : X → ℝ) (i : X) := ∑ j, C.row i j * v j

def iterateTable (v : X → ℝ) : ℕ → X → ℝ
  | 0 => v
  | j+1 => applyTable C (iterateTable v j)

def term (t : ℝ) (j : ℕ) : ℝ := t ^ j / j.factorial

def sectionSum (v : X → ℝ) (k : ℕ) (t : ℝ) (i : X) :=
  ∑ j ∈ range (k+1), term t j * iterateTable C v j i

def expCeiling (u : ℝ) (k : ℕ) :=
  (∑ j ∈ range (k+1), term u j) + 2 * term u (k+1)

def certified (v : X → ℝ) (k : ℕ) (t : ℝ) (i : X) :=
  sectionSum C v k t i / expCeiling (C.rate*t) k

/-- Moment equations on the retained states, allowing nonnegative inflow at the cap. -/
def Dominates (p dp : ℝ → X → ℝ) (T : ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 T, ∀ i,
    0 ≤ p t i ∧
    HasDerivWithinAt (fun u => p u i) (dp t i) (Set.Icc 0 T) t ∧
    applyTable C (p t) i ≤ dp t i + C.rate * p t i

def eff (p : ℝ → X → ℝ) (t : ℝ) (i : X) :=
  Real.exp (C.rate*t) * p t i

end GraphPruning
