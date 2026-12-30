module

public import Bicomb.Stats

@[expose] public noncomputable section

namespace Bicomb

/-- For a clade on at least three leaves, neither child is a singleton. -/
def branchAt (c : Labels) (h : Hierarchy) : Prop :=
  c ∈ h ∧ ∀ i ∈ c, c.erase i ∉ h

def giraffeAt (y : ℕ) : Hierarchy :=
  insert (insert y quartetLabels) (insert {y} balanced)

end Bicomb
