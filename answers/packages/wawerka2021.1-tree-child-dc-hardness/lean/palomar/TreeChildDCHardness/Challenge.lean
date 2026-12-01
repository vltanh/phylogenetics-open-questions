import TreeChildDCHardness.Defs

namespace TreeChildDCHardnessChallenge

open TreeChildDCHardness
open scoped BigOperators

theorem network_binary_tree_child : BinaryTreeChild (n := n) (L := L) := by
  sorry

theorem root_reaches (s : Switching n) (v : Vertex n L) :
    Relation.ReflTransGen Arc Vertex.root v := by
  sorry

theorem network_acyclic (v : Vertex n L) : ¬ Relation.TransGen Arc v v := by
  sorry

theorem temporal_on_arc {u v : Vertex n L} (h : Arc u v) :
    if isRetic v then time u = time v else time u < time v := by
  sorry

theorem normal_parent_condition {r : Vertex n L} (hr : isRetic r = true)
    {u v : Vertex n L} (hu : Arc u r) (hv : Arc v r) (hne : u ≠ v) :
    ¬ Relation.TransGen Arc u v ∧ ¬ Relation.TransGen Arc v u := by
  sorry

theorem arc_not_shortcut {u v w : Vertex n L}
    (huv : Arc u v) (huw : Arc u w) (hwv : Relation.TransGen Arc w v) : False := by
  sorry

theorem all_leaves_contemporaneous (x : Taxon n L) :
    time (Vertex.leaf x) = L + n + 6 := by
  sorry

theorem reticulation_count :
    Fintype.card {v : Vertex n L // isRetic v = true} = 2*n := by
  sorry

theorem local_display (s : Switching n) : LocalDisplay (L := L) s (expansion s) := by
  sorry

theorem local_display_unique (s : Switching n)
    (F G : Vertex n L → BTree (Taxon n L))
    (hF : LocalDisplay s F) (hG : LocalDisplay s G) : F = G := by
  sorry

theorem leafPath_realized (s : Switching n) (x : Taxon n L) :
    BTree.At (displayedTree s) (leafPath (L := L) s x) x := by
  sorry

theorem displayed_tree_unique_labels (s : Switching n) :
    (displayedTree (L := L) s).leaves.Nodup := by
  sorry

theorem leaf_depth_identity (s : Switching n) (x : Taxon n L) :
    (leafPath (L := L) s x).length = baseDepth x + extraDepth (L := L) s x := by
  sorry

theorem exact_cost_identity (s : Switching n) (es : List (Label n × Label n)) :
    cost (L := L) s es = baseOffset (L := L) es + delta (L := L) s es -
      ((es.map fun e => lcaDepth (L := L) s e.1 e.2).sum : ℕ) := by
  sorry

theorem delta_bound (s : Switching n) (es : List (Label n × Label n)) :
    delta (L := L) s es ≤ errorBound n es.length := by
  sorry

theorem lca_sum_bounds (s : Switching n) (es : List (Label n × Label n)) :
    L * uncut s es ≤ (es.map fun e => lcaDepth (L := L) s e.1 e.2).sum ∧
    (es.map fun e => lcaDepth (L := L) s e.1 e.2).sum ≤
      L * uncut s es + es.length*(n+6) := by
  sorry

theorem threshold_gap (s : Switching n) (es : List (Label n × Label n))
    (k : ℕ) (hk : k ≤ es.length) :
    (cut (variableArm s) es ≤ k →
      cost (L := armLength n es.length) s es ≤ threshold es k) ∧
    (k < cut (variableArm s) es →
      threshold es k + 3 ≤ cost (L := armLength n es.length) s es) := by
  sorry

theorem switching_threshold_iff (s : Switching n)
    (es : List (Label n × Label n)) (k : ℕ) (hk : k ≤ es.length) :
    cost (L := armLength n es.length) s es ≤ threshold es k ↔
      cut (variableArm s) es ≤ k := by
  sorry

theorem reduction_iff (es : List (Label n × Label n)) (k : ℕ)
    (hk : k ≤ es.length) :
    ThreeTerminalCut es k ↔ ConstructedODT es k := by
  sorry

theorem every_species_in_gene (es : List (Label n × Label n)) (x : Taxon n L) :
    x ∈ (geneTree (L := L) es).leaves := by
  sorry

theorem polynomial_output_counts (es : List (Label n × Label n)) :
    Fintype.card (Vertex n (armLength n es.length)) =
      6*n*es.length+48*es.length+38*n+31 ∧
    Fintype.card (Taxon n (armLength n es.length)) =
      3*n*es.length+24*es.length+17*n+16 ∧
    (geneTree (L := armLength n es.length) es).leaves.length =
      6*n*es.length+51*es.length+34*n+30 := by
  sorry

theorem nonnegative_threshold (es : List (Label n × Label n)) (k : ℕ) :
    0 ≤ threshold es k := by
  sorry

theorem taxa_card : Fintype.card (Taxon n L) = 7+3*L+5*n := by
  sorry

theorem vertices_card : Fintype.card (Vertex n L) = 13+6*L+14*n := by
  sorry

theorem gene_edges_count (es : List (Label n × Label n)) :
    (geneTree (L := L) es).edges = 6*es.length+22+12*L+20*n := by
  sorry

theorem coloring_lift_surjective (c : Coloring n) : variableArm (liftColoring c) = c := by
  sorry

end TreeChildDCHardnessChallenge
