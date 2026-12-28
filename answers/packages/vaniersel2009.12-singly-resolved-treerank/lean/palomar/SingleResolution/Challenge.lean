module

public import SingleResolution.Defs

public section

namespace SingleResolution

open scoped BigOperators

theorem single_subprofile_eq {X : Taxa} {A B : Profile} (ha : Single X A) (hb : Single X B)
    (subset : A ⊆ B) : A = B := by
  sorry

theorem reflected_single_profile {X : Taxa} {T R : Profile} {N : Network}
    (reflection : Reflects N X T) (singleT : Single X T) (singleR : Single X R)
    (fromSwitching : ∀ t ∈ R, N.displays t) : R = T := by
  sorry

theorem sn_laminar {X C D : Taxa} {T : Profile}
    (dense : Dense X T) (cX : C ⊆ X) (dX : D ⊆ X) (hC : SN T C)
    (hD : SN T D) : Disjoint C D ∨ C ⊆ D ∨ D ⊆ C := by
  sorry

theorem level_le_total_rank (N : Network) : N.levelAtMost (Rank N) := by
  sorry

theorem side_bound (r sinks edges : ℕ) (sinkBound : sinks ≤ r)
    (edgeBound : edges ≤ 3 * r + sinks) : edges + sinks ≤ 5 * r := by
  sorry

theorem box_threshold (width mass : ℕ) (positive : 0 < width)
    (large : 16 * width ^ 2 ≤ mass) :
    4 * mass < (mass / width) ^ 2 := by
  sorry

end SingleResolution
