module

public import Bicomb.PdaGraft
public import Bicomb.Singleton

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

variable {x y s c u v q : Labels} {a b t g h : Hierarchy}

theorem mem_graft (hg : Binary c g) (t : Hierarchy) (u : Labels) :
    c ∈ graft t c u g :=
  Finset.mem_insert_of_mem (Finset.mem_union_right _ (binary_root hg))

private theorem union_cut (h : q ⊆ s) (hd : Disjoint s c) :
    (q ∪ c) ∩ s = q := by
  rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h,
    Finset.disjoint_iff_inter_eq_empty.mp hd.symm, Finset.union_empty]

private theorem carry_cut (h : q ⊆ s) (hd : Disjoint s c) (u : Labels) :
    carry c u q ∩ s = q := by
  unfold carry
  split
  · exact union_cut h hd
  · exact Finset.inter_eq_left.mpr h

/-- The surviving restriction forgets the new clade and its insertion site. -/
theorem graft_restrict (ht : Binary s t) (hg : Binary c g) (hd : Disjoint s c)
    (hu : u ∈ t) : restrictTree (graft t c u g) s = t := by
  ext v
  simp only [restrictTree, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨w,hw,rfl⟩,hne⟩
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rwa [union_cut (Growth.below ht hu) hd]
    rcases Finset.mem_union.mp hw with hw | hw
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hw
      rwa [carry_cut (Growth.below ht hq) hd]
    · have he := Finset.disjoint_of_subset_left (Growth.below hg hw) hd.symm
      exact (hne.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp he)).elim
  · intro hv
    refine ⟨⟨carry c u v, ?_, carry_cut (Growth.below ht hv) hd u⟩, cluster_nonempty ht hv⟩
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv))

/-- Restriction to the new clade recovers its entire tree. -/
theorem graft_inside (ht : Binary s t) (hg : Binary c g) (hd : Disjoint s c)
    (u : Labels) : restrictTree (graft t c u g) c = g := by
  ext v
  simp only [restrictTree, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨w,hw,rfl⟩,hne⟩
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rw [Finset.inter_eq_right.mpr Finset.subset_union_right]
      exact binary_root hg
    rcases Finset.mem_union.mp hw with hw | hw
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hw
      by_cases h : u ⊂ q
      · rw [carry, ite_eq_left h, Finset.inter_eq_right.mpr Finset.subset_union_right]
        exact binary_root hg
      · rw [carry, ite_eq_right h] at hne
        have he := Finset.disjoint_of_subset_left (Growth.below ht hq) hd
        exact (hne.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp he)).elim
    · rwa [Finset.inter_eq_left.mpr (Growth.below hg hw)]
  · intro hv
    exact ⟨⟨v, Finset.mem_insert_of_mem (Finset.mem_union_right _ hv),
      Finset.inter_eq_left.mpr (Growth.below hg hv)⟩, cluster_nonempty hg hv⟩

private theorem graft_parent (ht : Binary s t) (hg : Binary c g) (hd : Disjoint s c)
    (hu : u ∈ t) (hv : v ∈ t) (hm : v ∪ c ∈ graft t c u g) : u ⊆ v := by
  rcases Finset.mem_insert.mp hm with he | hm
  · have he' := congrArg (· ∩ s) he
    rw [union_cut (Growth.below ht hv) hd, union_cut (Growth.below ht hu) hd] at he'
    exact he'.symm.subset
  rcases Finset.mem_union.mp hm with hm | hm
  · obtain ⟨q,hq,he⟩ := Finset.mem_image.mp hm
    have he' := congrArg (· ∩ s) he
    rw [carry_cut (Growth.below ht hq) hd, union_cut (Growth.below ht hv) hd] at he'
    subst q
    by_cases h : u ⊂ v
    · exact h.1
    rw [carry, ite_eq_right h] at he
    obtain ⟨i,hi⟩ := Shape.tips hg
    have hi' : i ∈ v := he.symm ▸ Finset.mem_union_right v hi
    exact (Finset.disjoint_left.mp hd (Growth.below ht hv hi') hi).elim
  · obtain ⟨i,hi⟩ := cluster_nonempty ht hv
    exact (Finset.disjoint_left.mp hd (Growth.below ht hv hi)
      (Growth.below hg hm (Finset.mem_union_left _ hi))).elim

theorem graft_injective (ht : Binary s t) (hg : Binary c g) (hh : Binary c h)
    (hd : Disjoint s c) (hu : u ∈ t) (hv : v ∈ t)
    (he : graft t c u g = graft t c v h) : g = h ∧ u = v := by
  constructor
  · have he' := congrArg (fun r => restrictTree r c) he
    simpa only [graft_inside ht hg hd, graft_inside ht hh hd] using he'
  · apply Finset.Subset.antisymm
    · apply graft_parent ht hg hd hu hv
      rw [he]
      exact Finset.mem_insert_self _ _
    · apply graft_parent ht hh hd hv hu
      rw [← he]
      exact Finset.mem_insert_self _ _

private def HasGraft (x c : Labels) (h : Hierarchy) : Prop :=
  ∃ g, Binary c g ∧ ∃ u ∈ restrictTree h (x \ c), graft (restrictTree h (x \ c)) c u g = h

private theorem ungraft_left (ha : Binary x a) (hb : Binary y b) (hd : Disjoint x y)
    (hc : c ∈ a) (ih : c ⊂ x → HasGraft x c a) :
    HasGraft (x ∪ y) c (fork x y a b) := by
  have hcx := Growth.below ha hc
  have hy : Disjoint y c := Finset.disjoint_of_subset_right hcx hd.symm
  by_cases hxc : x ⊆ c
  · obtain rfl := Finset.Subset.antisymm hcx hxc
    unfold HasGraft
    rw [Finset.union_sdiff_cancel_left hd, Shape.fork_comm,
      Shape.restrict_left hb ha hd.symm (Finset.Subset.refl _) (Shape.tips hb),
      restrict_binary_self hb]
    exact ⟨a, ha, y, binary_root hb, graft_root hb _ _⟩
  obtain ⟨g,hg,u,hu,he⟩ := ih ⟨hcx,hxc⟩
  have hs := Finset.sdiff_nonempty.mpr hxc
  have hdis := Finset.disjoint_of_subset_left (Finset.sdiff_subset (t := c)) hd
  have ht := binary_restrict ha Finset.sdiff_subset hs
  unfold HasGraft
  rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hy,
    Shape.restrict_fork ha hb hd Finset.sdiff_subset (Finset.Subset.refl _)
      (Finset.union_nonempty.mpr (.inl hs)), restrict_binary_self hb]
  refine ⟨g,hg,u, Finset.mem_insert_of_mem (Finset.mem_union_left _ hu), ?_⟩
  rw [graft_left ht hb hdis hu, he, Finset.sdiff_union_of_subset hcx]

/-- Every proper clade is obtained by a unique graft on the complementary restriction. -/
theorem ungraft (hb : Binary x h) (hc : c ∈ h) (hcx : c ⊂ x) :
    ∃ g, Binary c g ∧ ∃ u ∈ restrictTree h (x \ c), graft (restrictTree h (x \ c)) c u g = h := by
  change HasGraft x c h
  induction hb with
  | leaf i =>
    rw [Finset.mem_singleton] at hc
    exact (hcx.2 hc.symm.subset).elim
  | node ha hb hd iha ihb =>
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact (hcx.2 (Finset.Subset.refl _)).elim
    rcases Finset.mem_union.mp hc with hc | hc
    · exact ungraft_left ha hb hd hc (iha hc)
    · rw [Shape.fork_comm, Finset.union_comm]
      exact ungraft_left hb ha hd.symm hc (ihb hc)

end Bicomb
