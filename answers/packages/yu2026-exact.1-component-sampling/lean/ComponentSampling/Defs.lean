module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace ComponentSampling

/-- The stemmed binary tree count on a fixed set of labels. -/
def treeCount (b : ℕ) : ℕ :=
  if b = 0 then 0 else ∏ j ∈ Finset.range (b - 1), (2 * j + 1)

/-- Inclusion–exclusion count for disjoint prohibited pairs among the labels. -/
def cherryCount (b f : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (f + 1), (-1 : ℤ) ^ j * (f.choose j : ℤ) * (treeCount (b - j) : ℤ)

end ComponentSampling
