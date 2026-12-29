module

public import LogDetBound.LogDefs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section
namespace LogDetBound

noncomputable section

open Matrix
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Stationary substitution generator. Reversibility and the choice of time unit
are immaterial for the two-lineage argument. -/
structure Rate (ι : Type*) [Fintype ι] where
  π : ι → ℝ
  Q : Mat ι
  positive : ∀ i, 0 < π i
  total : ∑ i, π i = 1
  off : ∀ i j, i ≠ j → 0 < Q i j
  rows : Q *ᵥ (fun _ => 1) = 0
  stationary : π ᵥ* Q = 0

/-- Time is measured in cumulative substitution units from the tips. -/
def transition (R : Rate ι) (t : ℝ) : Mat ι :=
  NormedSpace.exp (t • R.Q)

/-- Two descendants evolve independently from the state at their common ancestor. -/
def pairSite (R : Rate ι) (t : ℝ) : Mat ι :=
  (transition R t)ᵀ * diagonal R.π * transition R t

def weightedSquare (π x : ι → ℝ) : ℝ := ∑ i, π i * x i ^ 2

structure StationaryKernel (π : ι → ℝ) (P : Mat ι) : Prop where
  nonneg : ∀ i j, 0 ≤ P i j
  rows : ∀ i, ∑ j, P i j = 1
  station : ∀ j, ∑ i, π i * P i j = π j

end

end LogDetBound
