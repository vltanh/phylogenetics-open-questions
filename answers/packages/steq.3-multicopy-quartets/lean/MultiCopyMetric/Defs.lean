module

public import Mathlib

@[expose] public section

namespace MultiCopyMetric

open scoped BigOperators

-- This is the expected mass of distinct witness species, with one in Z
-- and the other outside Z. The finite set has already excluded s and t.
noncomputable def witnessMass {S : Type} [DecidableEq S]
    (species : Finset S) (mass : S → ℝ) : ℝ :=
  ∑ s ∈ species, ∑ t ∈ species.erase s, mass s * (1 - mass t)

-- The remaining two copies are in different arms, both outside arm i.
noncomputable def distinctArmMass {I : Type} [DecidableEq I]
    (arms : Finset I) (i : I) (r t : I → ℝ) : ℝ :=
  ∑ j ∈ arms.erase i, ∑ l ∈ (arms.erase i).erase j, r j * t l

noncomputable def halfEdge (a b c : ℝ) : ℝ :=
  ((b - 1) * (c - 1) + a - 1) / 2

end MultiCopyMetric
