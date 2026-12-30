module

public import SparseBirooted.SearchDefs
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

namespace SparseBirooted

variable {α : Type}

/-- Ordered choices of a stored subset and a candidate left part, including empty parts. -/
def splitCount (S : Finset α) : Nat :=
  ∑ T ∈ S.powerset, T.powerset.card

end SparseBirooted
