module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace LinearBME

/-- Pauplin weight for a path containing the given number of edges. -/
noncomputable def pairWeight (length : ℕ) : ℝ := 2 / (2 : ℝ) ^ length

/-- Tip mass in one rooted side, in terms of depth from its root. -/
noncomputable def sideMass (depth : ℕ) : ℝ := 1 / (2 : ℝ) ^ depth

noncomputable def treeLength {Pair : Type*}
    (pairs : Finset Pair) (length : Pair → ℕ) (distance : Pair → ℝ) : ℝ :=
  ∑ q ∈ pairs, pairWeight (length q) * distance q

noncomputable def sideAverage {Tip : Type*}
    (tips : Finset Tip) (depth : Tip → ℕ) (distance : Tip → ℝ) : ℝ :=
  ∑ i ∈ tips, sideMass (depth i) * distance i

noncomputable def crossedRow {Tip Opposite : Type*}
    (opposite : Finset Opposite) (aDepth : Tip → ℕ) (bDepth : Opposite → ℕ)
    (distance : Tip → Opposite → ℝ) (i : Tip) : ℝ :=
  ∑ j ∈ opposite, sideMass (aDepth i) * sideMass (bDepth j) * distance i j

end LinearBME
