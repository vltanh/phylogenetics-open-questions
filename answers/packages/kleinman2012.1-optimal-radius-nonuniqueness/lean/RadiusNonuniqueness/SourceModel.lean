import RadiusNonuniqueness.Defs

set_option autoImplicit false

namespace RadiusNonuniqueness

/-- The elaborated compatibility predicate is exactly the original pairwise model. -/
theorem acceptedTrees_source_iff (t : Topology) :
    t ∈ acceptedTrees ↔
      t ∈ nontrivialSplits.powersetCard 3 ∧ (t : Set ℕ).Pairwise compatible := by
  simp only [acceptedTrees, Finset.mem_filter]
  rfl

end RadiusNonuniqueness
