module

public import LocusQuartets.RootForest

@[expose] public noncomputable section

namespace LocusQuartets.Root

open scoped Classical

/-- The nodes of a candidate final tree are represented by their rooted subtrees. -/
def Tree.nodes : Tree → Finset Tree
  | .leaf i => {.leaf i}
  | .join l r => insert (.join l r) (l.nodes ∪ r.nodes)

theorem Tree.root_mem (t : Tree) : t ∈ t.nodes := by
  cases t <;> simp [nodes]

theorem Tree.node_trans {t x y : Tree} (hx : x ∈ t.nodes) (hy : y ∈ x.nodes) :
    y ∈ t.nodes := by
  induction t with
  | leaf i =>
    rw [nodes, Finset.mem_singleton] at hx
    rwa [← hx]
  | join l r il ir =>
    rw [nodes, Finset.mem_insert, Finset.mem_union] at hx ⊢
    rcases hx with rfl|hl|hr
    · simpa only [nodes, Finset.mem_insert, Finset.mem_union] using hy
    · exact Or.inr (Or.inl (il hl))
    · exact Or.inr (Or.inr (ir hr))

theorem Tree.node_le {t u : Tree} (hu : u ∈ t.nodes) : u.mergers ≤ t.mergers := by
  induction t with
  | leaf i =>
    rw [nodes, Finset.mem_singleton] at hu
    rw [hu]
  | join l r il ir =>
    rw [nodes, Finset.mem_insert, Finset.mem_union] at hu
    rcases hu with rfl|h|h
    · exact le_rfl
    · rw [mergers]
      have := il h
      omega
    · rw [mergers]
      have := ir h
      omega

theorem Tree.eq_of_node_le {t u : Tree} (hu : u ∈ t.nodes) (h : t.mergers ≤ u.mergers) :
    t = u := by
  cases t with
  | leaf i =>
    rw [nodes, Finset.mem_singleton] at hu
    exact hu.symm
  | join l r =>
    rw [nodes, Finset.mem_insert, Finset.mem_union] at hu
    rw [mergers] at h
    rcases hu with e|hl|hr
    · exact e.symm
    · have := node_le hl
      omega
    · have := node_le hr
      omega

theorem Tree.On.merger_count {m : ℕ} {t : Tree} (h : t.On m) :
    t.mergers + 1 = size m := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (shapes_iff.mpr h)
  exact (history_rank hq).1

theorem Tree.On.node {m : ℕ} {t u : Tree} (h : t.On m) (hu : u ∈ t.nodes) :
    u.On u.mask ∧ lineages u.mask ⊆ lineages m := by
  induction h with
  | leaf i hi =>
    rw [nodes, Finset.mem_singleton] at hu
    subst u
    exact ⟨.leaf i hi, Finset.Subset.refl _⟩
  | join order hd hcov hl hr il ir =>
    rw [nodes, Finset.mem_insert, Finset.mem_union] at hu
    rcases hu with rfl|h|h
    · have hh := Tree.On.join order hd hcov hl hr
      rw [hh.mask_eq]
      exact ⟨hh, Finset.Subset.refl _⟩
    · rw [← hcov]
      exact ⟨(il h).1, (il h).2.trans Finset.subset_union_left⟩
    · rw [← hcov]
      exact ⟨(ir h).1, (ir h).2.trans Finset.subset_union_right⟩

theorem Tree.nodes_disjoint {a b : ℕ} {l r : Tree} (hl : l.On a) (hr : r.On b)
    (hd : Disjoint (lineages a) (lineages b)) : Disjoint l.nodes r.nodes := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨i,hi⟩ := (lineages_nonempty _).mpr (hl.node hu).1.pos
  exact Finset.disjoint_left.mp hd ((hl.node hu).2 hi) ((hr.node hv).2 hi)

theorem Tree.On.initial_subset {t : Tree} {m : ℕ} (h : t.On m) : initial m ⊆ t.nodes := by
  induction h with
  | leaf m hm =>
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hm
    rw [hj, Finset.mem_singleton] at hi
    have hpow : 2^i = m := by
      apply lineages.injective
      simp [hi, hj, show lineages (2^j) = {j} by simp [lineages]]
    rw [hpow]
    exact root_mem _
  | join _ _ hu _ _ il ir =>
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    rw [nodes, Finset.mem_insert, Finset.mem_union]
    rw [← hu, Finset.mem_union] at hi
    exact Or.inr (hi.imp (fun h => il (Finset.mem_image.mpr ⟨i,h,rfl⟩))
      (fun h => ir (Finset.mem_image.mpr ⟨i,h,rfl⟩)))

theorem ordered_children (x y : Tree) :
    x ∈ (orderedJoin x y).nodes ∧ y ∈ (orderedJoin x y).nodes := by
  unfold orderedJoin
  split <;> simp [Tree.nodes, Tree.root_mem]

theorem Forest.incomparable {F : Finset Tree} (h : Forest F) {x y : Tree}
    (hx : x ∈ F) (hy : y ∈ F) (hs : x ∈ y.nodes) : x = y := by
  by_contra he
  obtain ⟨i,hi⟩ := (lineages_nonempty _).mpr (h.valid x hx).pos
  exact Finset.disjoint_left.mp (h.disjoint x hx y hy he) hi (((h.valid y hy).node hs).2 hi)

theorem Forest.unfinished {F : Finset Tree} {x y t : Tree} (h : Forest F)
    (hp : (x,y) ∈ F.offDiag) (ht : orderedJoin x y ∈ t.nodes) : t ∉ F := by
  intro mem
  obtain ⟨hx,hy,hne⟩ := Finset.mem_offDiag.mp hp
  obtain ⟨h₁,h₂⟩ := ordered_children x y
  exact hne ((h.incomparable hx mem (Tree.node_trans ht h₁)).trans
    (h.incomparable hy mem (Tree.node_trans ht h₂)).symm)

def cover (F : Finset Tree) : Finset ℕ := F.biUnion (fun t => lineages t.mask)

theorem cover_initial (m : ℕ) : cover (initial m) = lineages m := by
  ext i
  simp [cover, initial, Tree.mask, lineages, Nat.testBit_two_pow]

theorem cover_step {F : Finset Tree} {x y : Tree} (hp : (x,y) ∈ F.offDiag) :
    cover (step F x y) = cover F := by
  obtain ⟨hx,hy,_⟩ := Finset.mem_offDiag.mp hp
  ext i
  simp only [cover, Finset.mem_biUnion, step, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨t,rfl|⟨_,_,h⟩,hi⟩
    · rw [ordered_mask, lineages_union, Finset.mem_union] at hi
      exact hi.elim (fun h => ⟨x,hx,h⟩) fun h => ⟨y,hy,h⟩
    · exact ⟨t,h,hi⟩
  · rintro ⟨t,ht,hi⟩
    by_cases h : t = x
    · subst t
      exact ⟨orderedJoin x y, Or.inl rfl, by
        rw [ordered_mask, lineages_union]
        exact Finset.mem_union_left _ hi⟩
    by_cases h' : t = y
    · subst t
      exact ⟨orderedJoin x y, Or.inl rfl, by
        rw [ordered_mask, lineages_union]
        exact Finset.mem_union_right _ hi⟩
    exact ⟨t,Or.inr ⟨h',h,ht⟩,hi⟩

end LocusQuartets.Root
