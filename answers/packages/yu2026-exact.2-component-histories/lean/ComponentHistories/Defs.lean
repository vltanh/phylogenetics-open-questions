module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace ComponentHistories

/-- The death rate when each unordered pair of live lineages merges at rate one. -/
noncomputable def pairRate (p : ℕ) : ℝ := (p.choose 2 : ℝ)

/-- Weight of one specified ranked merger sequence, for 1 ≤ q ≤ p. -/
noncomputable def edgePathWeight (p q : ℕ) (time : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc q p,
    Real.exp (-(pairRate j) * time) /
      ∏ i ∈ (Finset.Icc q p).erase j, (pairRate i - pairRate j)

/-- Weight of a particular subset of extant blocks using the first parent. -/
noncomputable def splitWeight (g : ℝ) (total selected : ℕ) : ℝ :=
  g ^ selected * (1 - g) ^ (total - selected)

end ComponentHistories
