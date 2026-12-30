module

public import Bicomb.GrowthStats

@[expose] public noncomputable section

namespace Bicomb

/-- The clade rooted at the most recent common ancestor of the tips in a. -/
def leastOf (a c : Labels) (h : Hierarchy) : Prop :=
  c ∈ h ∧ a ⊆ c ∧ ∀ v ∈ h, a ⊆ v → c ⊆ v

/-- The most recent common ancestor of tips 0 and 2 is below the root,
and each of its children subtends at least two tips. -/
def leastBranch (x c : Labels) (h : Hierarchy) : Prop :=
  c ⊂ x ∧ 4 ≤ c.card ∧ branchAt c h ∧ leastOf {0,2} c h

end Bicomb
