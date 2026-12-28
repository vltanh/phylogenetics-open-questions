import RadiusNonuniqueness.Defs

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 0

namespace RadiusNonuniqueness

theorem tree_enumeration_complete :
    Finset.univ.image topology = acceptedTrees ∧ Function.Injective topology := by
  constructor
  · decide +kernel
  · intro t
    fin_cases t <;> decide +kernel

theorem tree_count : acceptedTrees.card = 105 := by
  rw [← tree_enumeration_complete.1,
    Finset.card_image_of_injective _ tree_enumeration_complete.2]
  rfl

theorem coefficient_bounds :
    (∀ (t : TreeId) (p : Coord), separationCount (topology t) p ≤ 3) ∧
    (∀ (t : TreeId) (x : Taxon) (p : Coord),
      separationCount (restricted (topology t) x) p ≤ 2) := by
  have hcard : ∀ t : TreeId, (topology t).card = 3 := by
    intro t
    fin_cases t <;> decide +kernel
  have hrestricted : ∀ (t : TreeId) (x : Taxon),
      (restricted (topology t) x).card ≤ 2 := by
    intro t
    fin_cases t <;> decide +kernel
  constructor
  · intro t pair
    exact (Finset.card_filter_le _ _).trans_eq (hcard t)
  · intro t x pair
    exact (Finset.card_filter_le _ _).trans (hrestricted t x)

end RadiusNonuniqueness
