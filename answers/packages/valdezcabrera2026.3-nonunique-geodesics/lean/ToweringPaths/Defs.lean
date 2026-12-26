module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace ToweringPaths

noncomputable def radialNorm {I : Type*} [Fintype I] (x : I → ℝ) : ℝ :=
  Real.sqrt (∑ i : I, (x i)^2)

noncomputable def squaredCandidate (a b c commonSquared : ℝ) : ℝ :=
  (a + b)^2 + c^2 + commonSquared

noncomputable def junctionTime (a b : ℝ) : ℝ := a / (a + b)

noncomputable def liftedPair (radius : ℝ) (direction : ℝ × ℝ) : ℝ × ℝ :=
  (radius * direction.1, radius * direction.2)

end ToweringPaths
