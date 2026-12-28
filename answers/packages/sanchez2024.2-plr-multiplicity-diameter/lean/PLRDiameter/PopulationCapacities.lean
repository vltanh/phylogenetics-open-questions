module

public import PLRDiameter.SpeciesValidity
public import PLRDiameter.Capacities
public import PLRDiameter.Graft

@[expose] public section

namespace PLRDiameter.SpeciesShape

theorem geneCount_append (xs ys : List Gene) (p : Path) :
    geneCount assignment (xs ++ ys) p =
      geneCount assignment xs p + geneCount assignment ys p := by
  simp [geneCount, List.filter_append]

theorem geneCount_genes_root (S : SpeciesShape) (p : Path) (c : Path → Nat) :
    geneCount assignment (S.genes p c) p = S.total p c := by
  unfold geneCount total
  congr 1
  apply List.filter_eq_self.mpr
  intro g hg
  simpa using genes_prefix S p c hg

theorem capacity_genes_root (S : SpeciesShape) (p : Path) (c : Path → Nat) :
    capacity assignment (S.genes p c) p = S.total p c - 1 := by
  simp only [capacity, geneCount_genes_root]

theorem geneCount_sibling_right (l r : SpeciesShape) (p : Path) (c : Path → Nat)
    {v : Path} (hv : v ∈ l.vertices (p ++ [false])) :
    geneCount assignment (r.genes (p ++ [true]) c) v = 0 := by
  unfold geneCount
  have hf : (r.genes (p ++ [true]) c).filter
      (fun g => decide (v.IsPrefix (assignment g))) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro g hg hh
    have hvg : v.IsPrefix (assignment g) := by simpa using hh
    exact branches_disjoint p (assignment g)
      ⟨(vertices_prefix l _ hv).trans hvg, genes_prefix r _ c hg⟩
  rw [hf]
  rfl

theorem geneCount_sibling_left (l r : SpeciesShape) (p : Path) (c : Path → Nat)
    {v : Path} (hv : v ∈ r.vertices (p ++ [true])) :
    geneCount assignment (l.genes (p ++ [false]) c) v = 0 := by
  unfold geneCount
  have hf : (l.genes (p ++ [false]) c).filter
      (fun g => decide (v.IsPrefix (assignment g))) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro g hg hh
    have hvg : v.IsPrefix (assignment g) := by simpa using hh
    exact branches_disjoint p (assignment g)
      ⟨genes_prefix l _ c hg, (vertices_prefix r _ hv).trans hvg⟩
  rw [hf]
  rfl

theorem capacity_fork_left (l r : SpeciesShape) (p : Path) (c : Path → Nat)
    {v : Path} (hv : v ∈ l.vertices (p ++ [false])) :
    capacity assignment ((l.fork r).genes p c) v =
      capacity assignment (l.genes (p ++ [false]) c) v := by
  simp only [capacity, genes, geneCount_append,
    geneCount_sibling_right l r p c hv, Nat.add_zero]

theorem capacity_fork_right (l r : SpeciesShape) (p : Path) (c : Path → Nat)
    {v : Path} (hv : v ∈ r.vertices (p ++ [true])) :
    capacity assignment ((l.fork r).genes p c) v =
      capacity assignment (r.genes (p ++ [true]) c) v := by
  simp only [capacity, genes, geneCount_append,
    geneCount_sibling_left l r p c hv, Nat.zero_add]

/-- The sum over actual vertices separates into the root capacity and the
recursive sum over its actual descendant species edges. -/
theorem sum_capacity_vertices (S : SpeciesShape) (p : Path) (c : Path → Nat) :
    ((S.vertices p).map (capacity assignment (S.genes p c))).sum =
      (S.total p c - 1) + S.belowCapacity p c := by
  induction S generalizing p with
  | tip => simp [vertices, capacity_genes_root, belowCapacity]
  | fork l r il ir =>
      have hl : (l.vertices (p ++ [false])).map
          (capacity assignment ((l.fork r).genes p c)) =
          (l.vertices (p ++ [false])).map
            (capacity assignment (l.genes (p ++ [false]) c)) := by
        apply List.map_congr_left
        intro v hv
        exact capacity_fork_left l r p c hv
      have hr : (r.vertices (p ++ [true])).map
          (capacity assignment ((l.fork r).genes p c)) =
          (r.vertices (p ++ [true])).map
            (capacity assignment (r.genes (p ++ [true]) c)) := by
        apply List.map_congr_left
        intro v hv
        exact capacity_fork_right l r p c hv
      simp only [vertices, List.map_cons, List.map_append, List.sum_cons,
        List.sum_append]
      rw [hl, hr, il, ir, capacity_genes_root]
      simp only [belowCapacity]
      omega

theorem J_genes_eq_belowCapacity (S : SpeciesShape) (c : Path → Nat) :
    J S.leafSet assignment (S.genes [] c) = S.belowCapacity [] c := by
  unfold J speciesEdges
  rw [speciesNodes_leafSet]
  have hroot : [] ∈ (S.vertices []).toFinset :=
    List.mem_toFinset.mpr (self_mem_vertices S [])
  have hsum := Finset.sum_erase_add (S.vertices []).toFinset
    (capacity assignment (S.genes [] c)) hroot
  rw [List.sum_toFinset _ (vertices_nodup S []), sum_capacity_vertices,
    capacity_genes_root] at hsum
  omega

theorem represented_genes_prefix (S : SpeciesShape) (p : Path) (c : Path → Nat)
    {s : Path} (hs : s ∈ represented assignment (S.genes p c)) : p.IsPrefix s := by
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
  exact genes_prefix S p c hg

theorem represented_genes_disjoint (l r : SpeciesShape) (p : Path) (c : Path → Nat) :
    Disjoint (represented assignment (l.genes (p ++ [false]) c))
      (represented assignment (r.genes (p ++ [true]) c)) := by
  rw [Finset.disjoint_left]
  intro s hl hr
  exact branches_disjoint p s
    ⟨represented_genes_prefix l _ c hl, represented_genes_prefix r _ c hr⟩

theorem represented_genes_fork (l r : SpeciesShape) (p : Path) (c : Path → Nat) :
    represented assignment ((l.fork r).genes p c) =
      represented assignment (l.genes (p ++ [false]) c) ∪
      represented assignment (r.genes (p ++ [true]) c) := by
  simp only [genes, represented, List.map_append, List.toFinset_append]

theorem represented_genes_card (S : SpeciesShape) (p : Path) (c : Path → Nat) :
    (represented assignment (S.genes p c)).card = S.occupied p c := by
  induction S generalizing p with
  | tip =>
      cases hc : c p with
      | zero => simp [genes, represented, occupied, hc]
      | succ n =>
          simp [genes, represented, occupied, hc, List.map_map, Function.comp_def, assignment,
            List.map_const']
          have hrep : (List.replicate (n + 1) p).toFinset = {p} := by
            ext x
            simp
          rw [hrep]
          rfl
  | fork l r il ir =>
      rw [represented_genes_fork,
        Finset.card_union_of_disjoint (represented_genes_disjoint l r p c), il, ir]
      rfl

end PLRDiameter.SpeciesShape
