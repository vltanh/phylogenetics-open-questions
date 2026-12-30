module

public import Bicomb.Projection

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical
variable {x s : Labels} {h : Hierarchy}

namespace Growth

theorem least_clade (hb : Binary x h) (hs : s ⊆ x) (hne : s.Nonempty) :
    ∃ u ∈ h, s ⊆ u ∧ ∀ v ∈ h, s ⊆ v → u ⊆ v := by
  let containing := h.filter fun v => s ⊆ v
  obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image containing Finset.card
    ⟨x, Finset.mem_filter.mpr ⟨binary_root hb, hs⟩⟩
  obtain ⟨hu, hsu⟩ := Finset.mem_filter.mp hu
  refine ⟨u, hu, hsu, ?_⟩
  intro v hv hsv
  rcases laminar hb hu hv with hle | hge | hd
  · exact hle
  · exact (Finset.eq_of_subset_of_card_le hge
      (hmin v (Finset.mem_filter.mpr ⟨hv, hsv⟩))).symm.subset
  · obtain ⟨i, hi⟩ := hne
    exact (Finset.disjoint_left.mp hd (hsu hi) (hsv hi)).elim

private theorem quartet_giraffe (y : ℕ) : quartetLabels ∈ giraffeAt y := by
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by decide : quartetLabels ∈ balanced))

private theorem no_triple {y : ℕ} (hy : y ∉ quartetLabels)
    {a : Labels} (ha : a ∈ giraffeAt y) : a.card ≠ 3 := by
  have hq : quartetLabels.card = 4 := by decide
  rcases Finset.mem_insert.mp ha with rfl | ha
  · rw [Finset.card_insert_of_notMem hy, hq]
    decide
  rcases Finset.mem_insert.mp ha with rfl | ha
  · simp
  · exact (by decide : ∀ z ∈ balanced, z.card ≠ 3) a ha

theorem quartet_root (hb : Binary (quartetLabels ∪ s) h) (hne : s.Nonempty)
    (hd : Disjoint quartetLabels s)
    (hg : ∀ y ∈ s, restrictTree h (insert y quartetLabels) = giraffeAt y) :
    branchAt quartetLabels h := by
  have hq : quartetLabels.Nonempty := by decide
  have hc : quartetLabels.card = 4 := by decide
  obtain ⟨u, hu, hqu, hmin⟩ := least_clade hb Finset.subset_union_left hq
  constructor
  · have hdis : Disjoint u s := by
      rw [Finset.disjoint_left]
      intro y hy hys
      have hnot := Finset.disjoint_left.mp hd.symm hys
      have hmem := quartet_giraffe y
      rw [← hg y hys, restrictTree, Finset.mem_filter, Finset.mem_image] at hmem
      obtain ⟨⟨v, hv, he⟩, _⟩ := hmem
      have hsub : quartetLabels ⊆ v := he ▸ Finset.inter_subset_left
      have hyv := hmin v hv hsub hy
      exact hnot (he ▸ Finset.mem_inter.mpr ⟨hyv, Finset.mem_insert_self _ _⟩)
    have hrev : u ⊆ quartetLabels := by
      intro i hi
      exact (Finset.mem_union.mp (below hb hu hi)).resolve_right
        (Finset.disjoint_left.mp hdis hi)
    exact Finset.Subset.antisymm hrev hqu ▸ hu
  · intro i hi hmem
    obtain ⟨y, hy⟩ := hne
    have hcard : (quartetLabels.erase i).card = 3 := by
      rw [Finset.card_erase_of_mem hi, hc]
    have hsub : quartetLabels.erase i ⊆ insert y quartetLabels :=
      (Finset.erase_subset _ _).trans (Finset.subset_insert _ _)
    have hm : quartetLabels.erase i ∈ giraffeAt y := by
      rw [← hg y hy]
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨_, hmem, Finset.inter_eq_left.mpr hsub⟩, Finset.card_pos.mp (by omega)⟩
    exact no_triple (Finset.disjoint_left.mp hd.symm hy) hm hcard

end Growth

/-- A common balanced quartet is a branching clade after retaining its outside tips. -/
theorem quartet_branch (hb : Binary x h) (hq : quartetLabels ⊆ x) (hs : s ⊆ x)
    (hne : s.Nonempty) (hd : Disjoint quartetLabels s)
    (hg : ∀ y ∈ s, restrictTree h (insert y quartetLabels) = giraffeAt y) :
    branchAt quartetLabels (restrictTree h (quartetLabels ∪ s)) := by
  refine Growth.quartet_root (binary_restrict hb (Finset.union_subset hq hs)
    (Finset.union_nonempty.mpr (.inr hne))) hne hd ?_
  intro y hy
  have hsub : insert y quartetLabels ⊆ quartetLabels ∪ s :=
    Finset.insert_subset (Finset.mem_union_right _ hy) Finset.subset_union_left
  rw [nested_restriction h hsub, hg y hy]

end Bicomb
