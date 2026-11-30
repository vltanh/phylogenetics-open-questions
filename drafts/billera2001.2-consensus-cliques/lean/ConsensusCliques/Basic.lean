import Mathlib

/-!
Algebraic definitions for the exact Fréchet spider formula.
The BHV metric/product realization is proved in the paper, not constructed here.
All code is a source-reviewed draft; no Lean compiler was invoked.
-/

open scoped BigOperators

namespace ConsensusCliques

variable {ι σ : Type*}

/-- A sample's ray label, its nonnegative radial edge length and its weight. -/
structure Datum (σ : Type*) where
  ray : σ
  radius : ℝ
  weight : ℝ

noncomputable def totalWeight [Fintype ι] (d : ι → Datum σ) : ℝ :=
  ∑ i, (d i).weight

noncomputable def totalMass [Fintype ι] (d : ι → Datum σ) : ℝ :=
  ∑ i, (d i).weight * (d i).radius

noncomputable def rayMass [Fintype ι] [DecidableEq σ]
    (d : ι → Datum σ) (s : σ) : ℝ :=
  ∑ i, if (d i).ray = s then (d i).weight * (d i).radius else 0

noncomputable def margin [Fintype ι] [DecidableEq σ]
    (d : ι → Datum σ) (s : σ) : ℝ :=
  2 * rayMass d s - totalMass d

/-- Metric-spider squared distance from point (s,r) to data point (ray,x). -/
noncomputable def spiderSq [DecidableEq σ] (s : σ) (r : ℝ)
    (d : Datum σ) : ℝ :=
  if s = d.ray then (r - d.radius)^2 else (r + d.radius)^2

noncomputable def spiderObjective [Fintype ι] [DecidableEq σ]
    (d : ι → Datum σ) (s : σ) (r : ℝ) : ℝ :=
  ∑ i, (d i).weight * spiderSq s r (d i)

noncomputable def originObjective [Fintype ι] (d : ι → Datum σ) : ℝ :=
  ∑ i, (d i).weight * (d i).radius^2

/-- The exact corrected output length for a proposed winning ray. -/
noncomputable def winningRadius [Fintype ι] [DecidableEq σ]
    (d : ι → Datum σ) (s : σ) : ℝ :=
  max 0 (margin d s / totalWeight d)

end ConsensusCliques
