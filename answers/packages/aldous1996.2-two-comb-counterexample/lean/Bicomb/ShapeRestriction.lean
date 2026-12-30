module

public import Bicomb.ShapeOrbit

@[expose] public noncomputable section

namespace Bicomb.Shape
open scoped Classical

variable {x y s t : Labels} {a b : Hierarchy}

theorem tips (hb : Binary x a) : x.Nonempty := by
  induction hb with
  | leaf i => exact Finset.singleton_nonempty i
  | node _ _ _ h _ => exact Finset.union_nonempty.mpr (.inl h)

theorem fork_comm (x y : Labels) (a b : Hierarchy) : fork x y a b = fork y x b a := by
  simp only [fork, Finset.union_comm]

theorem restrict_root (ha : Binary x a) (hs : s ⊆ x) (hne : s.Nonempty) :
    s ∈ restrictTree a s := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, binary_root ha,
    Finset.inter_eq_right.mpr hs⟩, hne⟩

private theorem restrict_other (ha : Binary x a) (hd : Disjoint x t) :
    restrictTree a (s ∪ t) = restrictTree a s := by
  have eq : a.image (fun u => u ∩ (s ∪ t)) = a.image (fun u => u ∩ s) := by
    refine Finset.image_congr fun u hu => ?_
    have hsub := Finset.mem_powerset.mp (Finset.mem_powerset.mp (binary_clusters ha) hu)
    have hdis := Finset.disjoint_of_subset_left hsub hd
    rw [Finset.inter_union_distrib_left, Finset.disjoint_iff_inter_eq_empty.mp hdis,
      Finset.union_empty]
  rw [restrictTree, eq, restrictTree]

theorem restrict_fork (ha : Binary x a) (hb : Binary y b) (hd : Disjoint x y)
    (hs : s ⊆ x) (ht : t ⊆ y) (hne : (s ∪ t).Nonempty) :
    restrictTree (fork x y a b) (s ∪ t) = fork s t (restrictTree a s) (restrictTree b t) := by
  have h₁ : restrictTree a (s ∪ t) = restrictTree a s :=
    restrict_other ha (Finset.disjoint_of_subset_right ht hd)
  have h₂ : restrictTree b (s ∪ t) = restrictTree b t := by
    rw [Finset.union_comm]
    exact restrict_other hb (Finset.disjoint_of_subset_right hs hd.symm)
  rw [← h₁, ← h₂]
  simp only [restrictTree, fork, Finset.image_insert, Finset.image_union,
    Finset.inter_eq_right.mpr (Finset.union_subset_union hs ht), Finset.filter_insert, hne,
    ite_true, Finset.filter_union]

theorem restrict_left (ha : Binary x a) (hb : Binary y b) (hd : Disjoint x y)
    (hs : s ⊆ x) (hne : s.Nonempty) :
    restrictTree (fork x y a b) s = restrictTree a s := by
  have he : restrictTree b ∅ = ∅ := by ext c; simp [restrictTree]; grind
  have eq := restrict_fork ha hb hd hs (Finset.empty_subset y) (by simpa)
  simpa [fork, he, Finset.insert_eq_of_mem (restrict_root ha hs hne)] using eq

theorem restrict_tip (ha : Binary x a) {i : ℕ} (hi : i ∈ x) :
    restrictTree a {i} = {{i}} := by
  ext c
  rw [Finset.mem_singleton]
  constructor
  · intro h
    obtain ⟨⟨u, _, rfl⟩, z, hz⟩ := (show (∃ u ∈ a, u ∩ {i} = c) ∧ c.Nonempty by
      simpa only [restrictTree, Finset.mem_filter, Finset.mem_image] using h)
    obtain ⟨hu, hi'⟩ := Finset.mem_inter.mp hz
    rw [Finset.mem_singleton] at hi'
    subst z
    exact Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hu)
  · rintro rfl
    exact restrict_root ha (Finset.singleton_subset_iff.mpr hi) (Finset.singleton_nonempty i)

def cherry (i j : ℕ) : Hierarchy := {{i}, {j}, {i,j}}

theorem restrict_pair (ha : Binary x a) {i j : ℕ} (hi : i ∈ x) (hj : j ∈ x) :
    restrictTree a {i,j} = cherry i j := by
  ext c
  simp only [cherry, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    rw [restrictTree, Finset.mem_filter, Finset.mem_image] at h
    obtain ⟨⟨u, _, rfl⟩, z, hz⟩ := h
    rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz
    by_cases hui : i ∈ u
    · by_cases huj : j ∈ u
      · exact .inr (.inr (Finset.inter_eq_right.mpr
          (Finset.insert_subset hui (Finset.singleton_subset_iff.mpr huj))))
      · left
        ext w
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        grind
    · right; left
      ext w
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      grind
  · rintro (rfl | rfl | rfl)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨{i}, binary_singleton ha hi,
        Finset.inter_eq_left.mpr (by simp)⟩, Finset.singleton_nonempty _⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨{j}, binary_singleton ha hj,
        Finset.inter_eq_left.mpr (by simp)⟩, Finset.singleton_nonempty _⟩
    · exact restrict_root ha (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj))
        (by simp)

end Bicomb.Shape
