module

public import CircularRadius.Finite.Certificate13

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators
attribute [local instance] fintypePerm

namespace CircularRadius

theorem minimum_split_difference :
    (∀ i j : SystemId, i ≠ j → 1 ≤ (system i \ system j).card) ∧
    (system witnessS \ system witnessU).card = 1 ∧ witnessS ≠ witnessU := by
  constructor
  · intro i j hij
    have hne : system i ≠ system j := fun h => hij (enumeration_complete.2 h)
    have hn : (system i \ system j).Nonempty := by
      apply Finset.sdiff_nonempty.mpr
      intro hsub
      exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [system_card i, system_card j]))
    exact hn.card_pos
  · decide +kernel

end CircularRadius
