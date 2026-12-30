module

public import Bicomb.PdaInverse

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

/-- All rooted binary trees with leaf set x, represented by their clusters. -/
def trees (x : Labels) : Finset Hierarchy := x.powerset.powerset.filter (Binary x)

@[simp] theorem mem_trees {x : Labels} {h : Hierarchy} : h ∈ trees x ↔ Binary x h :=
  Finset.mem_filter.trans ⟨And.right, fun hb => ⟨binary_clusters hb,hb⟩⟩

theorem trees_singleton (i : ℕ) : trees {i} = {{{i}}} := by
  ext h
  rw [mem_trees, Finset.mem_singleton]
  constructor
  · intro hb
    exact (restrict_binary_self hb).symm.trans
      (Shape.restrict_tip hb (Finset.mem_singleton_self i))
  · rintro rfl
    exact Binary.leaf i

theorem trees_sum (x : Labels) (f : Hierarchy → ℝ) (hf : ∀ h, ¬ Binary x h → f h = 0)
    (E : Hierarchy → Prop) [DecidablePred E] :
    (∑ h ∈ x.powerset.powerset, if E h then f h else 0) = ∑ h ∈ (trees x).filter E, f h := by
  rw [Finset.sum_filter, trees, Finset.sum_filter]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hb : Binary x h
  · simp [hb]
  · simp [hb, hf h hb]

variable {x s c : Labels} {t : Hierarchy}

/-- Grafting parametrizes the extensions of one fixed survivor tree by a prescribed clade. -/
theorem graft_fiber (ht : Binary s t) (hd : Disjoint s c) :
    (trees (s ∪ c)).filter (fun h => c ∈ h ∧ restrictTree h s = t) =
      (trees c ×ˢ t).image (fun z => graft t c z.2 z.1) := by
  ext h
  rw [Finset.mem_filter, mem_trees, Finset.mem_image]
  constructor
  · rintro ⟨hb,hc,rfl⟩
    have hcx : c ⊂ s ∪ c := by
      obtain ⟨i,hi⟩ := Shape.tips ht
      exact ⟨Finset.subset_union_right, fun he =>
        Finset.disjoint_left.mp hd hi (he (Finset.mem_union_left _ hi))⟩
    have he := ungraft hb hc hcx
    rw [Finset.union_sdiff_cancel_right hd] at he
    obtain ⟨g,hg,u,hu,he⟩ := he
    exact ⟨(g,u), Finset.mem_product.mpr ⟨mem_trees.mpr hg, hu⟩, he⟩
  · rintro ⟨⟨g,u⟩,hm,rfl⟩
    obtain ⟨hg,hu⟩ := Finset.mem_product.mp hm
    have hbg := mem_trees.mp hg
    exact ⟨binary_graft ht hbg hd hu, mem_graft hbg t u, graft_restrict ht hbg hd hu⟩

theorem graft_sum (ht : Binary s t) (hd : Disjoint s c) (f : Hierarchy → ℝ) :
    ∑ h ∈ (trees (s ∪ c)).filter (fun h => c ∈ h ∧ restrictTree h s = t), f h =
      ∑ g ∈ trees c, ∑ u ∈ t, f (graft t c u g) := by
  have hinj : Set.InjOn (fun z : Hierarchy × Labels => graft t c z.2 z.1) ↑(trees c ×ˢ t) := by
    rintro ⟨g,u⟩ hm ⟨h,v⟩ hn he
    obtain ⟨hg,hu⟩ := Finset.mem_product.mp hm
    obtain ⟨hh,hv⟩ := Finset.mem_product.mp hn
    obtain ⟨h₁,h₂⟩ := graft_injective ht (mem_trees.mp hg) (mem_trees.mp hh) hd hu hv he
    exact Prod.ext h₁ h₂
  rw [graft_fiber ht hd, Finset.sum_image hinj, Finset.sum_product]

theorem graft_sum_sdiff (hcx : c ⊆ x) (ht : Binary (x \ c) t) (f : Hierarchy → ℝ) :
    ∑ h ∈ (trees x).filter (fun h => c ∈ h ∧ restrictTree h (x \ c) = t), f h =
      ∑ g ∈ trees c, ∑ u ∈ t, f (graft t c u g) := by
  simpa only [Finset.sdiff_union_of_subset hcx] using graft_sum ht Finset.disjoint_sdiff.symm f

theorem trees_fiber (hs : s.Nonempty) (_hd : Disjoint s c) (f : Hierarchy → ℝ) :
    ∑ h ∈ (trees (s ∪ c)).filter (fun h => c ∈ h), f h =
      ∑ t ∈ trees s, ∑ h ∈ (trees (s ∪ c)).filter
        (fun h => c ∈ h ∧ restrictTree h s = t), f h := by
  have hm : ∀ h ∈ (trees (s ∪ c)).filter (fun h => c ∈ h), restrictTree h s ∈ trees s :=
    fun _ hh => mem_trees.mpr (binary_restrict (mem_trees.mp (Finset.mem_filter.mp hh).1)
      Finset.subset_union_left hs)
  simpa only [Finset.filter_filter] using
    (Finset.sum_fiberwise_of_maps_to (g := fun h => restrictTree h s) hm f).symm

theorem trees_fiber_sdiff (hcx : c ⊂ x) (f : Hierarchy → ℝ) :
    ∑ h ∈ (trees x).filter (fun h => c ∈ h), f h =
      ∑ t ∈ trees (x \ c), ∑ h ∈ (trees x).filter
        (fun h => c ∈ h ∧ restrictTree h (x \ c) = t), f h := by
  simpa only [Finset.sdiff_union_of_subset hcx.1] using
    trees_fiber (Finset.sdiff_nonempty.mpr hcx.2) Finset.disjoint_sdiff.symm f

theorem trees_insert_fiber {i : ℕ} (hs : s.Nonempty) (hi : i ∉ s) (f : Hierarchy → ℝ) :
    ∑ h ∈ trees (s ∪ {i}), f h =
      ∑ t ∈ trees s, ∑ h ∈ (trees (s ∪ {i})).filter
        (fun h => {i} ∈ h ∧ restrictTree h s = t), f h := by
  have he : (trees (s ∪ {i})).filter (fun h => {i} ∈ h) = trees (s ∪ {i}) :=
    Finset.filter_eq_self.mpr fun _ hh =>
      binary_singleton (mem_trees.mp hh) (Finset.mem_union_right _ (Finset.mem_singleton_self i))
  simpa only [he] using trees_fiber hs (Finset.disjoint_singleton_right.mpr hi) f

/-- Every tree on an enlarged label set has a unique predecessor and a unique attachment site. -/
theorem trees_insert {i : ℕ} (hs : s.Nonempty) (hi : i ∉ s) (f : Hierarchy → ℝ) :
    ∑ h ∈ trees (insert i s), f h =
      ∑ t ∈ trees s, ∑ u ∈ t, f (graft t {i} u {{i}}) := by
  rw [← Finset.union_singleton, trees_insert_fiber hs hi]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [graft_sum (mem_trees.mp ht) (Finset.disjoint_singleton_right.mpr hi),
    trees_singleton, Finset.sum_singleton]

end Bicomb
