module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace OccurrenceSketch

def occurrence (m j : ℕ) : ℤ := if j < m then 1 else 0

def gapCount (a b : ℕ) : ℕ := (a - b) + (b - a)

end OccurrenceSketch
