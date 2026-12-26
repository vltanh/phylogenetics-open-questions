module
public import FastMulRFSCritical.Trees

@[expose] public section

namespace FastMulRFSCritical
open scoped BigOperators
variable {β : Type*} [DecidableEq β]

theorem image_sdiff_card_le (A B : Finset β) (f : β → β) :
    (A.image f \ B.image f).card ≤ (A \ B).card := by
  apply le_trans (Finset.card_le_card (show A.image f \ B.image f ⊆ (A \ B).image f from ?_))
    (Finset.card_image_le)
  intro x hx
  obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨a,haA,rfl⟩ := Finset.mem_image.mp ha
  apply Finset.mem_image.mpr
  refine ⟨a, Finset.mem_sdiff.mpr ⟨haA,?_⟩,rfl⟩
  intro hab
  exact hb (Finset.mem_image.mpr ⟨a,hab,rfl⟩)

theorem intersection_gain_le (A B H : Finset β) :
    (A ∩ H).card ≤ (B ∩ H).card + (A \ B).card := by
  apply le_trans (Finset.card_le_card (show A ∩ H ⊆ (B ∩ H) ∪ (A \ B) from ?_))
    (Finset.card_union_le _ _)
  intro x hx
  obtain ⟨ha,hh⟩ := Finset.mem_inter.mp hx
  by_cases hb : x ∈ B
  · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hb,hh⟩)
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha,hb⟩)

theorem score_gain_le (A B : Finset β) (o : Observation β) :
    score B o ≤ score A o + (B \ A).card := by
  exact le_trans (intersection_gain_le (B.image o.project) (A.image o.project) o.splits)
    (Nat.add_le_add_left (image_sdiff_card_le B A o.project) _)

end FastMulRFSCritical
