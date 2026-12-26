import Mathlib

open scoped BigOperators

namespace ToweringBudget

noncomputable def pendantBase {I : Type*} [Fintype I] (a b : I → ℝ) : ℝ :=
  ∑ i : I, (a i - b i)^2

noncomputable def pendantWeight {I : Type*} (a b : I → ℝ) (i : I) : ℝ :=
  4 * a i * b i

noncomputable def euclideanNorm {I : Type*} [Fintype I] (x : I → ℝ) : ℝ :=
  Real.sqrt (∑ i : I, (x i)^2)

end ToweringBudget
