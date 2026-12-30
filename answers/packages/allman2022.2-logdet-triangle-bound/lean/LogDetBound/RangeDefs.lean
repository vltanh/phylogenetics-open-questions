module

public import LogDetBound.PopulationDefs
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section
namespace LogDetBound

noncomputable section

open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Strict order in the sense of a nonzero positive semidefinite difference. -/
def rises (A B : Mat ι) : Prop := (B - A).PosSemidef ∧ A ≠ B

def blend (t : ℝ) (G H : Mat ι) : Mat ι := t • H + (1 - t) • G

def ratio (D A : Mat ι) : ℝ := A.det / D.det

inductive Shape
  | tree
  | triangle
  | balanced
  | skew

/-- Coordinates are determinant ratios in the order ab, ac, bc. -/
def region (s : Shape) (x y z : ℝ) : Prop :=
  0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧ 0 < z ∧ z < 1 ∧
  match s with
  | .tree => z = y ∧ y < x
  | .triangle => z = y ∧ y ^ 2 < x
  | .balanced => z < x ∧ z < y ∧ x + y < 1 + z
  | .skew => x < y ∧ x < z ∧ z * y < x

/-- A positive raw logDet distance expressed as a determinant ratio. -/
def coordinate (k : ℕ) (d : ℝ) : ℝ := Real.exp (-(k : ℝ) * d)

end

end LogDetBound
