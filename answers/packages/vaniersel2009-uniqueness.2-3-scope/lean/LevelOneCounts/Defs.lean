module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace LevelOneCounts

/-- A family of disjoint sets. An unassigned label can be absent from the subproblem. -/
abbrev Allocation (n roles : ℕ) :=
  {parts : Fin roles → Finset (Fin n) //
    ∀ {i j x}, x ∈ parts i → x ∈ parts j → i = j}

end LevelOneCounts
