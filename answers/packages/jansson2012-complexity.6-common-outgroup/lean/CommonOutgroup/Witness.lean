module

public import CommonOutgroup.Cut

@[expose] public section
namespace CommonOutgroup

noncomputable section

open Finset

variable {V C : Type*} {a r : ℕ}

theorem mem_block {x : Option V} {S : Finset (Option V)} :
    (node x : Leaf V C a r) ∈ block S ↔ x ∈ S := by
  classical
  simp [block, node_inj.eq_iff]

theorem anchor_not_block (b : Fin a) (S : Finset (Option V)) :
    (anchor b : Leaf V C a r) ∉ block S := by
  classical
  rintro h
  obtain ⟨v,_,e⟩ := mem_image.mp h
  exact node_ne_anchor _ _ e

theorem marker_not_block (j : C) (i : Fin r) (S : Finset (Option V)) :
    (marker j i : Leaf V C a r) ∉ block S := by
  classical
  rintro h
  obtain ⟨v,_,e⟩ := mem_image.mp h
  exact marker_ne_node _ _ _ e.symm

theorem mem_core [Fintype C] {x : Option V} {S : Finset (Option V)} {G : Graph V C} :
    node x ∈ core G S a r ↔ x ∈ S := by
  classical
  rw [core, mem_union, mem_block]
  suffices node x ∉ anchors V C a r ∪ marks V a r (univ \ colors G S) by
    exact or_iff_right this
  intro h
  rcases mem_union.mp h with h | h
  · obtain ⟨b,_,e⟩ := mem_image.mp h
    exact node_ne_anchor _ _ e.symm
  · obtain ⟨⟨j,i⟩,_,e⟩ := mem_image.mp h
    exact marker_ne_node _ _ _ e

theorem mem_anchor [Fintype C] (b : Fin a) (G : Graph V C) (S : Finset (Option V)) :
    anchor b ∈ core G S a r := by
  classical
  exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_image.mpr ⟨b, mem_univ _, rfl⟩))))

theorem mem_marker [Fintype C] {j : C} {i : Fin r} {G : Graph V C}
    {S : Finset (Option V)} :
    marker j i ∈ core G S a r ↔ j ∉ colors G S := by
  classical
  rw [core, mem_union, or_iff_left (marker_not_block _ _ _)]
  simp [marks, anchors, anchor, marker]

open scoped Classical in
theorem core_disjoint [Fintype C] [Fintype V]
    (G : Graph V C) (S : Finset (Option V)) :
    Disjoint (core G S a r) (block (univ \ S)) := by
  classical
  apply disjoint_left.mpr
  intro x hx hx'
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hx'
  exact (mem_sdiff.mp hv).2 (mem_core.mp hx)

theorem fork_laminar [Fintype V] [DecidableEq V]
    (K P Q : Finset (Taxon V)) (hp : P ⊆ K) (hq : Disjoint K Q) :
    ∀ U ∈ ({univ, K ∪ Q, K, P, Q} : Hierarchy V),
      ∀ W ∈ ({univ, K ∪ Q, K, P, Q} : Hierarchy V),
      U ⊆ W ∨ W ⊆ U ∨ Disjoint U W := by
  have hP : P ⊆ K ∪ Q := hp.trans subset_union_left
  have hd := Disjoint.mono_left hp hq
  intro U hU W hW
  simp only [mem_insert, mem_singleton] at hU hW
  rcases hU with rfl | rfl | rfl | rfl | rfl <;>
    rcases hW with rfl | rfl | rfl | rfl | rfl <;>
    simp [hp, hq, hq.symm, hP, hd, hd.symm]

variable [Fintype V] [Fintype C] {G : Graph V C} {S : Finset (Option V)}

theorem realize_tree (G : Graph V C) (S : Finset (Option V)) (a r : ℕ) :
    IsTree (realize G S a r) := by
  classical
  refine ⟨mem_filter.mpr ⟨mem_insert_self _ _, ?_⟩,
    fun _ hx => (mem_filter.mp hx).2, ?_⟩
  · exact one_lt_card.mpr ⟨node none, mem_univ _, node (some G.terminal), mem_univ _,
      node_inj.ne (by simp)⟩
  · intro U hU W hW
    exact fork_laminar (core G S a r) (block S) (block (univ \ S))
      subset_union_right (core_disjoint G S) U (mem_filter.mp hU).1 W (mem_filter.mp hW).1

omit [Fintype C] in
theorem display_filter {H : Hierarchy V} {x y z : Taxon V} (hne : x ≠ y)
    {U : Finset (Taxon V)} (hU : U ∈ H) (hx : x ∈ U) (hy : y ∈ U) (hz : z ∉ U) :
    (x,y,z) ∈ shown (H.filter (fun Y => 2 ≤ Y.card)) := by
  exact mem_shown.mpr ⟨hne, U,
    mem_filter.mpr ⟨hU, one_lt_card.mpr ⟨x,hx,y,hy,hne⟩⟩, hx, hy, hz⟩

theorem realize_fits (hs : Separates G S) (a r : ℕ) :
    demands G a r ⊆ shown (realize G S a r) := by
  classical
  intro t ht
  unfold realize
  dsimp only
  have h0 : none ∈ core G S a r := mem_core.mpr hs.1
  have ht0 : node (some G.terminal) ∉ core G S a r := mt mem_core.mp hs.2
  rcases (mem_filter.mp ht).2 with ⟨x, rfl | rfl⟩ | ⟨j, u, v, i, he, rfl⟩
  · exact display_filter (by simp [anchor]) (by simp) h0 (mem_anchor _ _ _) ht0
  · exact display_filter (by simp [anchor]) (by simp) (mem_anchor _ _ _) h0 ht0
  · have hne := (node_inj (C := C) (a := a) (r := r)).ne (G.ne he)
    by_cases hj : j ∈ colors G S
    · have hw (x : Option V) : node x ∈ core G S a r ∪ block (univ \ S) := by
        simp [mem_core, mem_block, em]
      exact display_filter hne (by simp) (hw u) (hw v)
        (by simp [mem_marker, hj, marker_not_block])
    · by_cases hu : u ∈ S
      · have hv : v ∈ S := by
          by_contra h
          exact hj (mem_colors.mpr ⟨u,hu,v,h,he⟩)
        exact display_filter hne (by simp) (mem_block.mpr hu) (mem_block.mpr hv)
          (marker_not_block _ _ _)
      · have hv : v ∉ S := fun h => hj (mem_colors.mpr ⟨v,h,u,hu,G.flip he⟩)
        exact display_filter hne (U := block (univ \ S)) (by simp)
          (by simp [mem_block, hu]) (by simp [mem_block, hv]) (marker_not_block _ _ _)

open scoped Classical in
theorem anchor_region {x : Leaf V C a r} {U : Finset (Leaf V C a r)}
    (hU : U ∈ realize G S a r) (hx : x ∈ U) (ha : x ∈ anchors V C a r) :
    core G S a r ⊆ U := by
  classical
  obtain ⟨b, _, rfl⟩ := mem_image.mp ha
  have h := (mem_filter.mp hU).1
  simp only [mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact subset_univ _
  · exact subset_union_left
  · exact Subset.refl _
  · exact False.elim (anchor_not_block _ _ hx)
  · exact False.elim (anchor_not_block _ _ hx)

open scoped Classical in
theorem outside_core {z : Leaf V C a r} (hz : z ∉ core G S a r) :
    z ∈ block univ ∪ marks V a r (colors G S) := by
  classical
  rcases z with _ | (b | v | ⟨j,i⟩)
  · exact mem_union.mpr (.inl (mem_block.mpr (mem_univ none)))
  · exact False.elim (hz (mem_anchor _ _ _))
  · exact mem_union.mpr (.inl (mem_block.mpr (mem_univ (some v))))
  · have hj : j ∈ colors G S := by_contra fun h => hz (mem_marker.mpr h)
    exact mem_union.mpr (.inr (mem_image.mpr ⟨(j,i),mem_product.mpr ⟨hj,mem_univ _⟩,rfl⟩))

end

end CommonOutgroup
