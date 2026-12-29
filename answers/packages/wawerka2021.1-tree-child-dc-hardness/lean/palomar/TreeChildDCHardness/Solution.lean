import TreeChildDCHardness.Main

namespace TreeChildDCHardnessChallenge

open TreeChildDCHardness
open scoped BigOperators

theorem network_binary_tree_child : BinaryTreeChild (n := n) (L := L) := by
  exact TreeChildDCHardness.network_binary_tree_child (n := n) (L := L)

theorem root_reaches (s : Switching n) (v : Vertex n L) :
    Relation.ReflTransGen Arc Vertex.root v := by
  exact TreeChildDCHardness.root_reaches s v

theorem network_acyclic (v : Vertex n L) : ¬ Relation.TransGen Arc v v := by
  exact TreeChildDCHardness.network_acyclic v

theorem temporal_on_arc {u v : Vertex n L} (h : Arc u v) :
    if isRetic v then time u = time v else time u < time v := by
  exact TreeChildDCHardness.temporal_on_arc h

theorem normal_parent_condition {r : Vertex n L} (hr : isRetic r = true)
    {u v : Vertex n L} (hu : Arc u r) (hv : Arc v r) (hne : u ≠ v) :
    ¬ Relation.TransGen Arc u v ∧ ¬ Relation.TransGen Arc v u := by
  exact TreeChildDCHardness.normal_parent_condition hr hu hv hne

theorem arc_not_shortcut {u v w : Vertex n L}
    (huv : Arc u v) (huw : Arc u w) (hwv : Relation.TransGen Arc w v) : False := by
  exact TreeChildDCHardness.arc_not_shortcut huv huw hwv

theorem all_leaves_contemporaneous (x : Taxon n L) :
    time (Vertex.leaf x) = L + n + 6 := by
  exact TreeChildDCHardness.all_leaves_contemporaneous x

theorem reticulation_count :
    Fintype.card {v : Vertex n L // isRetic v = true} = 2*n := by
  exact TreeChildDCHardness.reticulation_count (n := n) (L := L)

theorem local_display (s : Switching n) : LocalDisplay (L := L) s (expansion s) := by
  exact TreeChildDCHardness.local_display (L := L) s

theorem local_display_unique (s : Switching n)
    (F G : Vertex n L → BTree (Taxon n L))
    (hF : LocalDisplay s F) (hG : LocalDisplay s G) : F = G := by
  exact TreeChildDCHardness.local_display_unique s F G hF hG

theorem leafPath_realized (s : Switching n) (x : Taxon n L) :
    BTree.At (displayedTree s) (leafPath (L := L) s x) x := by
  exact TreeChildDCHardness.leafPath_realized s x

theorem displayed_tree_unique_labels (s : Switching n) :
    (displayedTree (L := L) s).leaves.Nodup := by
  exact TreeChildDCHardness.displayed_tree_unique_labels (L := L) s

theorem leaf_depth_identity (s : Switching n) (x : Taxon n L) :
    (leafPath (L := L) s x).length = baseDepth x + extraDepth (L := L) s x := by
  exact TreeChildDCHardness.leaf_depth_identity s x

theorem exact_cost_identity (s : Switching n) (es : List (Label n × Label n)) :
    cost (L := L) s es = baseOffset (L := L) es + delta (L := L) s es -
      ((es.map fun e => lcaDepth (L := L) s e.1 e.2).sum : ℕ) := by
  exact TreeChildDCHardness.exact_cost_identity (L := L) s es

theorem delta_bound (s : Switching n) (es : List (Label n × Label n)) :
    delta (L := L) s es ≤ errorBound n es.length := by
  exact TreeChildDCHardness.delta_bound (L := L) s es

theorem lca_sum_bounds (s : Switching n) (es : List (Label n × Label n)) :
    L * uncut s es ≤ (es.map fun e => lcaDepth (L := L) s e.1 e.2).sum ∧
    (es.map fun e => lcaDepth (L := L) s e.1 e.2).sum ≤
      L * uncut s es + es.length*(n+6) := by
  exact TreeChildDCHardness.lca_sum_bounds (L := L) s es

theorem threshold_gap (s : Switching n) (es : List (Label n × Label n))
    (k : ℕ) (hk : k ≤ es.length) :
    (cut (variableArm s) es ≤ k →
      cost (L := armLength n es.length) s es ≤ threshold es k) ∧
    (k < cut (variableArm s) es →
      threshold es k + 3 ≤ cost (L := armLength n es.length) s es) := by
  exact TreeChildDCHardness.threshold_gap s es k hk

theorem switching_threshold_iff (s : Switching n)
    (es : List (Label n × Label n)) (k : ℕ) (hk : k ≤ es.length) :
    cost (L := armLength n es.length) s es ≤ threshold es k ↔
      cut (variableArm s) es ≤ k := by
  exact TreeChildDCHardness.switching_threshold_iff s es k hk

theorem reduction_iff (es : List (Label n × Label n)) (k : ℕ)
    (hk : k ≤ es.length) :
    ThreeTerminalCut es k ↔ ConstructedODT es k := by
  exact TreeChildDCHardness.reduction_iff es k hk

theorem every_species_in_gene (es : List (Label n × Label n)) (x : Taxon n L) :
    x ∈ (geneTree (L := L) es).leaves := by
  exact TreeChildDCHardness.every_species_in_gene es x

theorem polynomial_output_counts (es : List (Label n × Label n)) :
    Fintype.card (Vertex n (armLength n es.length)) =
      6*n*es.length+48*es.length+38*n+31 ∧
    Fintype.card (Taxon n (armLength n es.length)) =
      3*n*es.length+24*es.length+17*n+16 ∧
    (geneTree (L := armLength n es.length) es).leaves.length =
      6*n*es.length+51*es.length+34*n+30 := by
  exact TreeChildDCHardness.polynomial_output_counts es

theorem nonnegative_threshold (es : List (Label n × Label n)) (k : ℕ) :
    0 ≤ threshold es k := by
  exact TreeChildDCHardness.nonnegative_threshold es k

theorem taxa_card : Fintype.card (Taxon n L) = 7+3*L+5*n := by
  exact TreeChildDCHardness.taxa_card (n := n) (L := L)

theorem vertices_card : Fintype.card (Vertex n L) = 13+6*L+14*n := by
  exact TreeChildDCHardness.vertices_card (n := n) (L := L)

theorem gene_edges_count (es : List (Label n × Label n)) :
    (geneTree (L := L) es).edges = 6*es.length+22+12*L+20*n := by
  exact TreeChildDCHardness.gene_edges_count (L := L) es

theorem coloring_lift_surjective (c : Coloring n) : variableArm (liftColoring c) = c := by
  exact TreeChildDCHardness.coloring_lift_surjective c

end TreeChildDCHardnessChallenge
