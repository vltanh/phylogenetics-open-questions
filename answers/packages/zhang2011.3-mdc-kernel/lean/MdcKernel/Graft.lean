module

public import MdcKernel.Shape

@[expose] public section

namespace MdcKernel
variable {α ι : Type*} [DecidableEq α] [Fintype ι]

 theorem lineages_node_left {g h : Tree α} {a : Finset α}
    (hd : Disjoint (leaves g) (leaves h)) (ha : a ⊆ leaves g) :
    lineages (.node g h) a = lineages g a := by
  have hz : lineages h a = 0 := by
    apply (lineages_zero_iff h a).mpr
    apply Finset.disjoint_left.mpr
    intro x hxh hxa
    exact Finset.disjoint_left.mp hd (ha hxa) hxh
  have hn : ¬ leaves g ∪ leaves h ⊆ a := by
    intro hs
    obtain ⟨x, hx⟩ := leaves_nonempty h
    exact Finset.disjoint_left.mp hd (ha (hs (Finset.mem_union_right _ hx))) hx
  simp [lineages, hn, hz]

 theorem lineages_node_right {g h : Tree α} {a : Finset α}
    (hd : Disjoint (leaves g) (leaves h)) (ha : a ⊆ leaves h) :
    lineages (.node g h) a = lineages h a := by
  have hz : lineages g a = 0 := by
    apply (lineages_zero_iff g a).mpr
    apply Finset.disjoint_left.mpr
    intro x hxg hxa
    exact Finset.disjoint_left.mp hd hxg (ha hxa)
  have hn : ¬ leaves g ∪ leaves h ⊆ a := by
    intro hs
    obtain ⟨x, hx⟩ := leaves_nonempty g
    exact Finset.disjoint_left.mp hd hx (ha (hs (Finset.mem_union_left _ hx)))
  simp [lineages, hn, hz]

 theorem dc_species_node (g l r : Tree α)
    (hd : Disjoint (leaves l) (leaves r)) :
    dc g (.node l r) = extra g (leaves l ∪ leaves r) + dc g l + dc g r := by
  unfold dc
  rw [clades, Finset.sum_insert (root_not_child_clades hd),
    Finset.sum_union (disjoint_clades hd)]
  omega

/-- Literal extra-lineage scores add under a shared binary join. Repeated
application proves score preservation for the kernel's common caterpillar. -/
 theorem dc_graft (g h s t : Tree α)
    (hd : Disjoint (leaves g) (leaves h))
    (hs : leaves s = leaves g) (ht : leaves t = leaves h) :
    dc (.node g h) (.node s t) = dc g s + dc h t := by
  have hst : Disjoint (leaves s) (leaves t) := by simpa [hs, ht] using hd
  rw [dc_species_node _ _ _ hst]
  have hroot : extra (.node g h) (leaves s ∪ leaves t) = 0 := by
    simp [extra, lineages, hs, ht]
  have hleft : dc (.node g h) s = dc g s := by
    apply Finset.sum_congr rfl
    intro a ha
    unfold extra
    rw [lineages_node_left hd (hs ▸ clade_subset s ha)]
  have hright : dc (.node g h) t = dc h t := by
    apply Finset.sum_congr rfl
    intro a ha
    unfold extra
    rw [lineages_node_right hd (ht ▸ clade_subset t ha)]
  rw [hroot, hleft, hright]
  omega

 theorem total_graft (g h : ι → Tree α) (s t : Tree α)
    (hd : ∀ i, Disjoint (leaves (g i)) (leaves (h i)))
    (hs : ∀ i, leaves s = leaves (g i))
    (ht : ∀ i, leaves t = leaves (h i)) :
    total (fun i => .node (g i) (h i)) (.node s t) = total g s + total h t := by
  unfold total
  calc
    (∑ i, dc (.node (g i) (h i)) (.node s t)) =
        ∑ i, (dc (g i) s + dc (h i) t) := by
      exact Finset.sum_congr rfl (fun i _ => dc_graft _ _ _ _ (hd i) (hs i) (ht i))
    _ = _ := Finset.sum_add_distrib

/-- Exact optimization over an explicit product of local resolutions. -/
 theorem product_optimum {J : Type*} [Fintype J] {β : J → Type*}
    (cost : ∀ j, β j → ℕ) (allowed : ∀ j, Set (β j)) (best : ∀ j, β j)
    (hbest : ∀ j, best j ∈ allowed j)
    (hmin : ∀ j, ∀ t ∈ allowed j, cost j (best j) ≤ cost j t) :
    (∀ j, best j ∈ allowed j) ∧
      ∀ t : (∀ j, β j), (∀ j, t j ∈ allowed j) →
        (∑ j, cost j (best j)) ≤ ∑ j, cost j (t j) := by
  constructor
  · exact hbest
  · intro t ht
    exact Finset.sum_le_sum (fun j _ => hmin j (t j) (ht j))

 theorem product_optimal_iff {J : Type*} [Fintype J] {β : J → Type*}
    (cost : ∀ j, β j → ℕ) (allowed : ∀ j, Set (β j))
    (best t : ∀ j, β j) (_hbest : ∀ j, best j ∈ allowed j)
    (hmin : ∀ j, ∀ u ∈ allowed j, cost j (best j) ≤ cost j u)
    (ht : ∀ j, t j ∈ allowed j) :
    (∑ j, cost j (t j)) = (∑ j, cost j (best j)) ↔
      ∀ j, cost j (t j) = cost j (best j) := by
  constructor
  · intro he j
    have hle : ∀ i, cost i (best i) ≤ cost i (t i) := fun i => hmin i (t i) (ht i)
    have hz : ∑ i, (cost i (t i) - cost i (best i)) = 0 := by
      rw [Finset.sum_tsub_distrib Finset.univ (fun i _ => hle i), he, Nat.sub_self]
    have hij := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j) (f := fun i => cost i (t i) - cost i (best i))
    have hj := hle j
    omega
  · intro he
    exact Finset.sum_congr rfl (fun j _ => he j)

end MdcKernel
