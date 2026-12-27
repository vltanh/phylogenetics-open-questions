module

public import FixedTierMixing.Height

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

/-- `lem:hazards` -/
theorem marker_hazards (A : ArcBag) (n r k : ℕ) (size : k+1 = n+2*r)
    (tree : TreeOn (roster k) (branches k) A)
    (L : Finset ℕ) (count : L.card = n)
    (labels : L ⊆ (range (k+1)).image (fun i => 2*i+1)) :
    (hazards A L).card ≤ 2*r := by
  let all := (range (k+1)).image (fun i => 2*i+1)
  have cap (p) : (A.map Prod.fst).count p ≤ 2 := by
    rw [tree.tails,branch_count]
    split_ifs <;> omega
  have term (x y) (e : (x,y) ∈ A) : Live A (L ∪ (all \ L)) y := by
    obtain ⟨i,hi,d⟩ := tree_terminal tree e
    have h : 2*i+1 ∈ all := mem_image.mpr ⟨_,hi,rfl⟩
    refine ⟨_,?_,d⟩
    by_cases m : 2*i+1 ∈ L
    · exact mem_union_left _ m
    exact mem_union_right _ (mem_sdiff.mpr ⟨h,m⟩)
  refine (hazard_bound A L _ (tree.heads.symm ▸ tree.nodup) cap term).trans ?_
  rw [card_sdiff_of_subset labels,count]
  have h : all.card ≤ k+1 := card_image_le.trans (card_range _).le
  change all.card - n ≤ _
  omega

end FixedTierMixing.Proof
