module

public import Bicomb.LeastDefs
public import Bicomb.GrowthGeometry

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

variable {x c d a : Labels} {h : Hierarchy}

theorem leastOf_unique (hc : leastOf a c h) (hd : leastOf a d h) : c = d :=
  Finset.Subset.antisymm (hc.2.2 d hd.1 hd.2.1) (hd.2.2 c hc.1 hc.2.1)

theorem leastBranch_unique (hc : leastBranch x c h) (hd : leastBranch x d h) : c = d :=
  leastOf_unique hc.2.2.2 hd.2.2.2

theorem leastOf_singleton (hc : leastOf a c h) {i : ℕ} (hi : i ∈ c)
    (he : c.erase i ∈ h) : i ∈ a := by
  by_contra hn
  have hs := Finset.subset_erase.mpr ⟨hc.2.1, hn⟩
  exact Finset.notMem_erase i c (hc.2.2 _ he hs hi)

private theorem trace_quartet (hc : leastOf {0,2} c h) {y : ℕ} (hy : y ∉ quartetLabels)
    (hg : restrictTree h (insert y quartetLabels) = giraffeAt y) :
    y ∉ c ∧ c ∩ insert y quartetLabels = quartetLabels := by
  have hpair : ({0,2} : Labels) ⊆ quartetLabels := by decide
  have hq : quartetLabels ∈ giraffeAt y :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by decide : quartetLabels ∈ balanced))
  rw [← hg, restrictTree, Finset.mem_filter, Finset.mem_image] at hq
  obtain ⟨⟨v, hv, he⟩, _⟩ := hq
  have hsv : quartetLabels ⊆ v := he ▸ Finset.inter_subset_left
  have hcv := hc.2.2 v hv (hpair.trans hsv)
  have hny : y ∉ c := fun hym => hy (he ▸ Finset.mem_inter.mpr
    ⟨hcv hym, Finset.mem_insert_self _ _⟩)
  refine ⟨hny, ?_⟩
  have hs : ({0,2} : Labels) ⊆ c ∩ insert y quartetLabels :=
    Finset.subset_inter hc.2.1 (hpair.trans (Finset.subset_insert _ _))
  have ht : c ∩ insert y quartetLabels ∈ giraffeAt y := by
    rw [← hg]
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨c, hc.1, rfl⟩,
      (show ({0,2} : Labels).Nonempty by decide).mono hs⟩
  have hn : y ∉ c ∩ insert y quartetLabels := fun h => hny (Finset.mem_inter.mp h).1
  rcases Finset.mem_insert.mp ht with h | ht
  · exact (hn (h.symm ▸ Finset.mem_insert_self _ _)).elim
  rcases Finset.mem_insert.mp ht with h | ht
  · exact (hn (h.symm ▸ Finset.mem_singleton_self _)).elim
  exact (by decide : ∀ t ∈ balanced, ({0,2} : Labels) ⊆ t → t = quartetLabels) _ ht hs

/-- In every giraffe with the prescribed balanced quartet, its outside tip lies beyond
the same branching clade, determined by tips 0 and 2. -/
theorem leastBranch_of_giraffe (hb : Binary x h) (hq : quartetLabels ⊆ x)
    {y : ℕ} (hy : y ∈ x \ quartetLabels)
    (hg : restrictTree h (insert y quartetLabels) = giraffeAt y) :
    ∃ c, leastBranch x c h ∧ y ∈ x \ c := by
  obtain ⟨hyx, hyn⟩ := Finset.mem_sdiff.mp hy
  have hpair : ({0,2} : Labels) ⊆ quartetLabels := by decide
  obtain ⟨c, hc⟩ := Growth.least_clade hb (hpair.trans hq) (by decide)
  change leastOf {0,2} c h at hc
  obtain ⟨hny, he⟩ := trace_quartet hc hyn hg
  have hsub : c ⊂ x := Finset.ssubset_iff_of_subset (Growth.below hb hc.1) |>.mpr ⟨y, hyx, hny⟩
  have hn : 4 ≤ c.card := by
    have qsub : quartetLabels ⊆ c := he ▸ Finset.inter_subset_left
    exact (show quartetLabels.card = 4 by decide) ▸ Finset.card_le_card qsub
  refine ⟨c, ⟨hsub, hn, ⟨hc.1, ?_⟩, hc⟩, Finset.mem_sdiff.mpr ⟨hyx, hny⟩⟩
  intro i hi hei
  have hqi := hpair (leastOf_singleton hc hi hei)
  have hbr := quartet_branch hb hq (Finset.singleton_subset_iff.mpr hyx)
    (Finset.singleton_nonempty _) (Finset.disjoint_singleton_right.mpr hyn)
    (fun z hz => by rw [Finset.mem_singleton] at hz; exact hz.symm ▸ hg)
  apply hbr.2 i hqi
  rw [Finset.union_singleton]
  have hne : (quartetLabels.erase i).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hqi, show quartetLabels.card = 4 by decide]; decide)
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_, hei, by rw [Finset.erase_inter, he]⟩, hne⟩

end Bicomb
