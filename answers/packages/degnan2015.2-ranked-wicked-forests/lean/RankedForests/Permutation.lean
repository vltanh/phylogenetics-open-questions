module

public import RankedForests.Defs

@[expose] public section
namespace RankedForests
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem exchange_below :
    ∀ i : Fin 4, ∀ a b : Fin 32, below (exchange i a) (exchange i b) = below a b := by
  decide +kernel

theorem masks_bounded : ∀ s ∈ rankings 5, (∀ m ∈ s, m < 32) ∧
    ∀ j : Fin 5, ∀ m ∈ lineages 5 s j, m < 32 := by
  decide +kernel

theorem swap_rankings : ∀ i : Fin 4, ∀ s ∈ rankings 5,
    swapLabels i s ∈ rankings 5 ∧ swapLabels i (swapLabels i s) = s := by
  decide +kernel

theorem lineage_permutation : ∀ i : Fin 4, ∀ s ∈ rankings 5, ∀ j : Fin 5,
    (lineages 5 (swapLabels i s) j).Perm ((lineages 5 s j).map (exchange i)) := by
  decide +kernel

end RankedForests
