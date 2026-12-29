module

public import LogDetBound.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
namespace LogDetBound

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- LogDet for equal leaf marginals, exactly with the alphabet-size normalization. -/
def logDet (p : ι → ℝ) (F : Mat ι) : ℝ :=
  -(Real.log (F.det / (Matrix.diagonal p).det)) / (Fintype.card ι : ℝ)

/-- The sister coordinate of the normalized triple (dAB,dAC,dAC). -/
def normalizedSister (p : ι → ℝ) (A B : Mat ι) : ℝ :=
  logDet p A / (logDet p A + 2 * logDet p B)

end
end LogDetBound
