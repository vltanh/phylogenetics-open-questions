module

public import Bicomb.GrowthTree
public import Bicomb.PdaDefs

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

variable {x y s c u : Labels} {a b t g : Hierarchy}

theorem cluster_nonempty (ht : Binary s t) (hu : u ∈ t) : u.Nonempty := by
  obtain ⟨_, _, h⟩ := Growth.subtree ht hu
  exact Shape.tips h

theorem child_disjoint (ha : Binary x a) (hb : Binary y b) (hd : Disjoint x y) :
    Disjoint a b := by
  refine Finset.disjoint_left.mpr fun _ hu hv => ?_
  obtain ⟨i,hi⟩ := cluster_nonempty ha hu
  exact Finset.disjoint_left.mp (Growth.disjoint_below ha hb hd hu hv) hi hi

private theorem strict_child (ha : Binary x a) (hb : Binary y b) (hd : Disjoint x y)
    (hu : u ∈ a) : u ⊂ x ∪ y := by
  obtain ⟨i,hi⟩ := Shape.tips hb
  exact ⟨Finset.Subset.trans (Growth.below ha hu) Finset.subset_union_left,
    fun he => Finset.disjoint_left.mp hd (Growth.below ha hu (he (Finset.mem_union_right _ hi))) hi⟩

theorem root_notMem_children (ha : Binary x a) (hb : Binary y b) (hd : Disjoint x y) :
    x ∪ y ∉ a ∪ b := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · exact (strict_child ha hb hd h).2 (Finset.Subset.refl _)
  · rw [Finset.union_comm] at h
    exact (strict_child hb ha hd.symm h).2 (Finset.Subset.refl _)

theorem binary_size (ht : Binary s t) : (t.card : ℝ) = 2*s.card - 1 := by
  induction ht with
  | leaf i => norm_num
  | node ha hb hd iha ihb =>
    rw [fork, Finset.card_insert_of_notMem (root_notMem_children ha hb hd),
      Finset.card_union_of_disjoint (child_disjoint ha hb hd), Finset.card_union_of_disjoint hd]
    push_cast
    rw [iha, ihb]
    ring

/-- When the stem above a cluster is subdivided, the added tips occur in each strict ancestor. -/
def carry (c u q : Labels) : Labels := if u ⊂ q then q ∪ c else q

/-- Attach the tree g on c by subdividing the stem above the cluster u of t. -/
def graft (t : Hierarchy) (c u : Labels) (g : Hierarchy) : Hierarchy :=
  insert (u ∪ c) (t.image (carry c u) ∪ g)

theorem graft_root (ht : Binary s t) (c : Labels) (g : Hierarchy) :
    graft t c s g = fork s c t g := by
  have he : t.image (carry c s) = t.image id := by
    refine Finset.image_congr fun q hq => ?_
    have h : ¬s ⊂ q := fun hh => hh.2 (Growth.below ht hq)
    simp [carry, h]
  rw [graft, he, Finset.image_id, fork]

theorem graft_left (ha : Binary x a) (hb : Binary y b) (hd : Disjoint x y)
    (hu : u ∈ a) (c : Labels) (g : Hierarchy) :
    graft (fork x y a b) c u g = fork (x ∪ c) y (graft a c u g) b := by
  have he : b.image (carry c u) = b.image id := by
    refine Finset.image_congr fun q hq => ?_
    obtain ⟨i,hi⟩ := cluster_nonempty ha hu
    have h : ¬u ⊂ q :=
      fun hh => Finset.disjoint_left.mp (Growth.disjoint_below ha hb hd hu hq) hi (hh.1 hi)
    simp [carry, h]
  have hr : carry c u (x ∪ y) = x ∪ c ∪ y := by
    rw [carry, ite_eq_left (strict_child ha hb hd hu)]
    ac_rfl
  simp only [graft, fork, Finset.image_insert, Finset.image_union, he, Finset.image_id, hr]
  ext q
  simp only [Finset.mem_insert, Finset.mem_union]
  tauto

theorem graft_right (ha : Binary x a) (hb : Binary y b) (hd : Disjoint x y)
    (hu : u ∈ b) (c : Labels) (g : Hierarchy) :
    graft (fork x y a b) c u g = fork x (y ∪ c) a (graft b c u g) := by
  rw [Shape.fork_comm, graft_left hb ha hd.symm hu, Shape.fork_comm]

theorem binary_graft (ht : Binary s t) (hg : Binary c g) (hd : Disjoint s c) (hu : u ∈ t) :
    Binary (s ∪ c) (graft t c u g) := by
  induction ht with
  | leaf i =>
    rw [Finset.mem_singleton] at hu
    rw [hu, graft_root (Binary.leaf i)]
    exact Binary.node (Binary.leaf i) hg hd
  | @node x y a b ha hb hxy iha ihb =>
    rcases Finset.mem_insert.mp hu with rfl | hu
    · rw [graft_root (Binary.node ha hb hxy)]
      exact Binary.node (Binary.node ha hb hxy) hg hd
    obtain ⟨hxc, hyc⟩ := Finset.disjoint_union_left.mp hd
    rcases Finset.mem_union.mp hu with hu | hu
    · rw [graft_left ha hb hxy hu, show x ∪ y ∪ c = x ∪ c ∪ y by ac_rfl]
      exact Binary.node (iha hxc hu) hb (Finset.disjoint_union_left.mpr ⟨hxy,hyc.symm⟩)
    · rw [graft_right ha hb hxy hu, Finset.union_assoc]
      exact Binary.node ha (ihb hyc hu) (Finset.disjoint_union_right.mpr ⟨hxy,hxc⟩)

end Bicomb
