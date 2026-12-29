module

public import PLRDiameter.Geometry
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace PLRDiameter

variable {G : Type}

def queryEdges (S : Finset Path) (σ : G → Path) (q : List G) : Finset Path :=
  (speciesEdges S).filter fun p => q.all fun g => decide (p.IsPrefix (σ g))

def queryInternalEdges (S : Finset Path) (σ : G → Path) (q : List G) : Finset Path :=
  (internalSpeciesEdges S).filter fun p => q.all fun g => decide (p.IsPrefix (σ g))

theorem mem_queryEdges {S : Finset Path} {σ : G → Path} {q : List G} {p : Path} :
    p ∈ queryEdges S σ q ↔ p ∈ speciesEdges S ∧ ∀ g ∈ q, p.IsPrefix (σ g) := by
  simp [queryEdges, List.all_eq_true]

theorem mem_queryInternalEdges {S : Finset Path} {σ : G → Path} {q : List G} {p : Path} :
    p ∈ queryInternalEdges S σ q ↔
      p ∈ speciesEdges S ∧ p ∉ S ∧ ∀ g ∈ q, p.IsPrefix (σ g) := by
  simp [queryInternalEdges, internalSpeciesEdges, List.all_eq_true, and_assoc]

theorem prefix_length_le_query_card {S : Finset Path} {σ : G → Path}
    {q : List G} {p : Path} (hq : q ≠ []) (hs : ∀ g ∈ q, σ g ∈ S)
    (hp : ∀ g ∈ q, p.IsPrefix (σ g)) : p.length ≤ (queryEdges S σ q).card := by
  let A := (prefixes p).toFinset.erase []
  have hcard : A.card = p.length := by
    dsimp [A]
    rw [Finset.card_erase_of_mem]
    · rw [List.toFinset_card_of_nodup (prefixes_nodup p), prefixes_length]
      omega
    · simp [mem_prefixes]
  obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil q hq
  have hsub : A ⊆ queryEdges S σ q := by
    intro a ha
    obtain ⟨ha0, ham⟩ := Finset.mem_erase.mp ha
    have hap : a.IsPrefix p := (mem_prefixes a p).mp (List.mem_toFinset.mp ham)
    apply mem_queryEdges.mpr
    constructor
    · apply Finset.mem_erase.mpr
      exact ⟨ha0, (mem_speciesNodes S a).mpr ⟨σ g, hs g hg, hap.trans (hp g hg)⟩⟩
    · intro x hx
      exact hap.trans (hp x hx)
  rw [← hcard]
  exact Finset.card_le_card hsub

theorem pathDistance_le_query_card {S : Finset Path} {σ : G → Path}
    {q : List G} {p r : Path} (hq : q ≠ []) (hs : ∀ g ∈ q, σ g ∈ S)
    (hp : ∀ g ∈ q, p.IsPrefix (σ g)) (hr : ∀ g ∈ q, r.IsPrefix (σ g)) :
    pathDistance p r ≤ (queryEdges S σ q).card := by
  obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil q hq
  rcases List.prefix_or_prefix_of_prefix (hp g hg) (hr g hg) with h | h
  · rw [pathDistance_of_prefix h]
    exact (Nat.sub_le _ _).trans (prefix_length_le_query_card hq hs hr)
  · rw [pathDistance_symm, pathDistance_of_prefix h]
    exact (Nat.sub_le _ _).trans (prefix_length_le_query_card hq hs hp)

theorem query_card_le_internal_add_one {S : Finset Path} (hS : Species S)
    {σ : G → Path} {q : List G} (hq : q ≠ []) (hs : ∀ g ∈ q, σ g ∈ S) :
    (queryEdges S σ q).card ≤ (queryInternalEdges S σ q).card + 1 := by
  obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil q hq
  have hsub : queryEdges S σ q ⊆ insert (σ g) (queryInternalEdges S σ q) := by
    intro p hp
    obtain ⟨hpe, hpq⟩ := mem_queryEdges.mp hp
    by_cases hps : p ∈ S
    · exact Finset.mem_insert.mpr (Or.inl (hS.2.1 p hps (σ g) (hs g hg) (hpq g hg)))
    · exact Finset.mem_insert.mpr (Or.inr (mem_queryInternalEdges.mpr ⟨hpe, hps, hpq⟩))
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

theorem query_internal_card_of_no_leaf {S : Finset Path} {σ : G → Path} {q : List G}
    (h : ∀ p ∈ queryEdges S σ q, p ∉ S) :
    queryEdges S σ q = queryInternalEdges S σ q := by
  ext p
  constructor
  · intro hp
    obtain ⟨he, hq⟩ := mem_queryEdges.mp hp
    exact mem_queryInternalEdges.mpr ⟨he, h p hp, hq⟩
  · intro hp
    obtain ⟨he, _, hq⟩ := mem_queryInternalEdges.mp hp
    exact mem_queryEdges.mpr ⟨he, hq⟩

theorem node_path_bound {S : Finset Path} {σ : G → Path}
    {a b : GeneTree G} {M : GeneTree G → GeneTree G}
    (ha : a.Admissible S σ) (hb : b.Admissible S σ) (hm : a.Matching b M)
    {u : GeneTree G} (hu : u ∈ a.internals) :
    pathDistance (u.species σ) ((M u).species σ) ≤ (queryEdges S σ u.leaves).card := by
  have hun := GeneTree.internal_mem_nodes hu
  have huv := GeneTree.admissible_of_mem_nodes ha hun
  have hmatch := hm u hun
  have hmv := GeneTree.reconciled_of_mem_nodes hb.1 hmatch.1
  exact pathDistance_le_query_card
    (GeneTree.leaves_nonempty (GeneTree.reconciled_branching huv.1))
    (fun g hg => GeneTree.leaf_species_mem huv.1 hg)
    (fun g hg => GeneTree.map_prefix_leaves huv.1 hg)
    (fun g hg => GeneTree.map_prefix_leaves hmv (hmatch.2.1 hg))

theorem node_combined_bound {S : Finset Path} (hS : Species S) {σ : G → Path}
    {a b : GeneTree G} {M : GeneTree G → GeneTree G}
    (ha : a.Admissible S σ) (hb : b.Admissible S σ) (hm : a.Matching b M)
    {u : GeneTree G} (hu : u ∈ a.internals) :
    pathDistance (u.species σ) ((M u).species σ) +
      (if u.label = (M u).label then 0 else 1) ≤
      (queryInternalEdges S σ u.leaves).card + 1 := by
  have hun := GeneTree.internal_mem_nodes hu
  have huv := GeneTree.admissible_of_mem_nodes ha hun
  have hmatch := hm u hun
  have hmv := GeneTree.reconciled_of_mem_nodes hb.1 hmatch.1
  have hnonempty := GeneTree.leaves_nonempty (GeneTree.reconciled_branching huv.1)
  have hpath := node_path_bound ha hb hm hu
  by_cases he : u.label = (M u).label
  · simp only [he, ite_true, Nat.add_zero]
    exact hpath.trans (query_card_le_internal_add_one hS hnonempty
      (fun g hg => GeneTree.leaf_species_mem huv.1 hg))
  · have hnone : ∀ p ∈ queryEdges S σ u.leaves, p ∉ S := by
      intro p hp hps
      have hpq := (mem_queryEdges.mp hp).2
      have hspecies : ∀ g ∈ u.leaves, σ g = p := by
        intro g hg
        exact (hS.2.1 p hps (σ g) (GeneTree.leaf_species_mem huv.1 hg) (hpq g hg)).symm
      have huDup := GeneTree.pure_internal_duplication huv.1
        (GeneTree.internal_of_mem_internals hu) hspecies
      have hmDup := GeneTree.pure_lca_duplication hmv
        (GeneTree.matching_internal ha hm hu) hmatch hnonempty hspecies
      exact he (huDup.trans hmDup.symm)
    rw [query_internal_card_of_no_leaf hnone] at hpath
    simp only [he, ite_false]
    omega

theorem finite_list_double_count {A B : Type} (xs : List A) (ys : Finset B)
    (p : A → B → Bool) :
    (xs.map fun x => (ys.filter fun y => p x y).card).sum =
      ∑ y ∈ ys, (xs.filter fun x => p x y).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hc : ∀ y, ((x :: xs).filter fun z => p z y).length =
          (if p x y then 1 else 0) + (xs.filter fun z => p z y).length := by
        intro y
        by_cases h : p x y <;> simp [h, Nat.add_comm]
      simp only [List.map_cons, List.sum_cons, hc, Finset.sum_add_distrib]
      rw [ih]
      simp

theorem sum_query_edges (S : Finset Path) (σ : G → Path) (t : GeneTree G) :
    (t.internals.map fun u => (queryEdges S σ u.leaves).card).sum =
      ∑ p ∈ speciesEdges S, GeneTree.containedCount (fun g => decide (p.IsPrefix (σ g))) t := by
  exact finite_list_double_count t.internals (speciesEdges S)
    (fun u p => u.leaves.all fun g => decide (p.IsPrefix (σ g)))

theorem sum_query_internal_edges (S : Finset Path) (σ : G → Path) (t : GeneTree G) :
    (t.internals.map fun u => (queryInternalEdges S σ u.leaves).card).sum =
      ∑ p ∈ internalSpeciesEdges S,
        GeneTree.containedCount (fun g => decide (p.IsPrefix (σ g))) t := by
  exact finite_list_double_count t.internals (internalSpeciesEdges S)
    (fun u p => u.leaves.all fun g => decide (p.IsPrefix (σ g)))

/-- Sharp directed path capacity bound, for arbitrary admissible maps. -/
theorem directedPath_le_J {S : Finset Path} {σ : G → Path}
    {a b : GeneTree G} {M : GeneTree G → GeneTree G}
    (ha : a.Admissible S σ) (hb : b.Admissible S σ) (hm : a.Matching b M) :
    directedPath σ a M ≤ J S σ a.leaves := by
  calc
    directedPath σ a M ≤
        (a.internals.map fun u => (queryEdges S σ u.leaves).card).sum :=
      list_sum_map_le _ _ _ (fun u hu => node_path_bound ha hb hm hu)
    _ = ∑ p ∈ speciesEdges S,
        GeneTree.containedCount (fun g => decide (p.IsPrefix (σ g))) a := sum_query_edges S σ a
    _ ≤ J S σ a.leaves :=
      Finset.sum_le_sum (fun p _ => GeneTree.clade_capacity (GeneTree.reconciled_branching ha.1) σ p)

/-- Sharp directed path-plus-label capacity bound. -/
theorem directed_combined_le_K {S : Finset Path} (hS : Species S) {σ : G → Path}
    {a b : GeneTree G} {M : GeneTree G → GeneTree G}
    (ha : a.Admissible S σ) (hb : b.Admissible S σ) (hm : a.Matching b M) :
    directedPath σ a M + directedLabel a M ≤ K S σ a.leaves := by
  have hnodes := list_sum_map_le a.internals
    (fun u => pathDistance (u.species σ) ((M u).species σ) +
      if u.label = (M u).label then 0 else 1)
    (fun u => (queryInternalEdges S σ u.leaves).card + 1)
    (fun u hu => node_combined_bound hS ha hb hm hu)
  rw [list_sum_map_add, list_sum_map_add] at hnodes
  have hones : (a.internals.map fun _ => 1).sum = a.internals.length := by simp
  rw [hones, sum_query_internal_edges] at hnodes
  have hi := GeneTree.internal_count_le (GeneTree.reconciled_branching ha.1)
  have hc : (∑ p ∈ internalSpeciesEdges S,
      GeneTree.containedCount (fun g => decide (p.IsPrefix (σ g))) a) ≤
      ∑ p ∈ internalSpeciesEdges S, capacity σ a.leaves p :=
    Finset.sum_le_sum (fun p _ => GeneTree.clade_capacity (GeneTree.reconciled_branching ha.1) σ p)
  unfold K directedPath directedLabel
  omega

end PLRDiameter
