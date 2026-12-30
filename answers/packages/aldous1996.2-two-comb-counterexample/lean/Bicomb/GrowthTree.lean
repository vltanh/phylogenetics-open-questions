module

public import Bicomb.GrowthStats
public import Bicomb.ShapeRestriction

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

variable {x c s u v : Labels} {h : Hierarchy}

theorem binary_restrict (hb : Binary x h) (hs : s ⊆ x) (hne : s.Nonempty) :
    Binary s (restrictTree h s) := by
  induction hb generalizing s with
  | leaf i =>
    obtain ⟨j,hj⟩ := hne
    have hji : j = i := Finset.mem_singleton.mp (hs hj)
    subst j
    have he := Finset.Subset.antisymm hs (Finset.singleton_subset_iff.mpr hj)
    subst s
    rw [Shape.restrict_tip (Binary.leaf i) (Finset.mem_singleton_self i)]
    exact Binary.leaf i
  | @node x y a b ha hb hd iha ihb =>
    have eq : s ∩ x ∪ s ∩ y = s := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hs]
    by_cases h₁ : (s ∩ x).Nonempty
    · by_cases h₂ : (s ∩ y).Nonempty
      · have hdis := Finset.disjoint_of_subset_left
          (Finset.inter_subset_right (s₁ := s)) (Finset.disjoint_of_subset_right
            (Finset.inter_subset_right (s₁ := s)) hd)
        have hnew := Binary.node (iha Finset.inter_subset_right h₁)
          (ihb Finset.inter_subset_right h₂) hdis
        rw [← Shape.restrict_fork ha hb hd Finset.inter_subset_right
          Finset.inter_subset_right (Finset.union_nonempty.mpr (.inl h₁)), eq] at hnew
        exact hnew
      · rw [Finset.not_nonempty_iff_eq_empty.mp h₂, Finset.union_empty] at eq
        have hsub := Finset.inter_eq_left.mp eq
        rw [Shape.restrict_left ha hb hd hsub hne]
        exact iha hsub hne
    · rw [Finset.not_nonempty_iff_eq_empty.mp h₁, Finset.empty_union] at eq
      have hsub := Finset.inter_eq_left.mp eq
      rw [Shape.fork_comm, Shape.restrict_left hb ha hd.symm hsub hne]
      exact ihb hsub hne

namespace Growth

theorem below (hb : Binary x h) (hu : u ∈ h) : u ⊆ x :=
  Finset.mem_powerset.mp (Finset.mem_powerset.mp (binary_clusters hb) hu)

theorem disjoint_below {y : Labels} {g : Hierarchy} (ha : Binary x h) (hb : Binary y g)
    (hd : Disjoint x y) (hu : u ∈ h) (hv : v ∈ g) : Disjoint u v :=
  Finset.disjoint_of_subset_left (below ha hu) (Finset.disjoint_of_subset_right (below hb hv) hd)

/-- The clusters of a rooted tree are nested or disjoint. -/
theorem laminar (hb : Binary x h) (hu : u ∈ h) (hv : v ∈ h) :
    u ⊆ v ∨ v ⊆ u ∨ Disjoint u v := by
  induction hb with
  | leaf i =>
    rw [Finset.mem_singleton] at hu hv
    exact .inl ((hu.trans hv.symm).subset)
  | node ha hb hd iha ihb =>
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact .inr (.inl (below (Binary.node ha hb hd) hv))
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact .inl (below (Binary.node ha hb hd) (Finset.mem_insert_of_mem hu))
    rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hv with hv | hv
    · exact iha hu hv
    · exact .inr (.inr (disjoint_below ha hb hd hu hv))
    · exact .inr (.inr (disjoint_below hb ha hd.symm hu hv))
    · exact ihb hu hv

theorem subtree (hb : Binary x h) (hc : c ∈ h) : ∃ g ⊆ h, Binary c g := by
  induction hb with
  | leaf i =>
    rw [Finset.mem_singleton] at hc
    exact ⟨_, Finset.Subset.refl _, hc.symm ▸ Binary.leaf i⟩
  | node ha hb hd iha ihb =>
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact ⟨_, Finset.Subset.refl _, Binary.node ha hb hd⟩
    rcases Finset.mem_union.mp hc with hc | hc
    · obtain ⟨g, hg, ht⟩ := iha hc
      exact ⟨g, fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_left _ (hg h)), ht⟩
    · obtain ⟨g, hg, ht⟩ := ihb hc
      exact ⟨g, fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_right _ (hg h)), ht⟩

end Growth

/-- A clade with at least three tips has at most one singleton child. -/
theorem erase_unique (hb : Binary x h) (_hc : c ∈ h) (hn : 3 ≤ c.card) {i j : ℕ}
    (hi : i ∈ c) (hj : j ∈ c) (hei : c.erase i ∈ h) (hej : c.erase j ∈ h) : i = j := by
  by_contra hne
  rcases Growth.laminar hb hei hej with h₁ | h₂ | hd
  · exact Finset.notMem_erase _ _ (h₁ (Finset.mem_erase.mpr ⟨Ne.symm hne, hj⟩))
  · exact Finset.notMem_erase _ _ (h₂ (Finset.mem_erase.mpr ⟨hne, hi⟩))
  · have sub : c.erase i ∪ c.erase j ⊆ c :=
      Finset.union_subset (Finset.erase_subset _ _) (Finset.erase_subset _ _)
    have ht := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem hi, Finset.card_erase_of_mem hj]
      at ht
    omega

end Bicomb
