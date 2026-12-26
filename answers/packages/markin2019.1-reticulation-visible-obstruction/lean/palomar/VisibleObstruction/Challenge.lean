module
public import VisibleObstruction.StatementOrchardDefs

@[expose] public section

namespace VisibleObstructionChallenge
open VisibleObstruction

theorem witness_valid : Valid witness := by
  sorry

theorem witness_reticulation_visible : ReticulationVisible witness := by
  sorry

theorem exactly_two_reticulations :
    ((Finset.univ : Finset (Fin 14)).filter (IsRetic witness.edges)).card = 2 := by
  sorry

theorem witness_not_tree_child :
    ∃ v : Fin 14, (children witness.edges v).Nonempty ∧
      ∀ w ∈ children witness.edges v, IsRetic witness.edges w := by
  sorry

theorem witness_display (s : Switch 2) : display witness s = displayTable s := by
  sorry

theorem witness_displays_inputs (i : Fin 3) :
    display witness (chosenSwitches i) = inputTrees i := by
  sorry

theorem common_cluster_in_inputs : ∀ i : Fin 3, commonCluster ∈ inputTrees i := by
  sorry

theorem distinct_inputs : Function.Injective inputTrees := by
  sorry

theorem input_rf_distances :
    rf (inputTrees 0) (inputTrees 1) = 2 ∧
    rf (inputTrees 0) (inputTrees 2) = 4 ∧
    rf (inputTrees 1) (inputTrees 2) = 2 := by
  sorry

theorem display_count_bound {n k l : ℕ} (N : Network n k l) :
    ((Finset.univ : Finset (Switch k)).image (display N)).card ≤ 2 ^ k := by
  sorry

theorem rf_triangle {l : ℕ} (A B C : Clades l) :
    rf A C ≤ rf A B + rf C B := by
  sorry

theorem witness_not_separated : ¬ Separated witness commonCluster := by
  sorry

theorem no_long_order_path {m : ℕ} (hm : 2 ≤ m) (p : Fin m → Fin 14) :
    ¬ OrderPath witness.edges p := by
  sorry

theorem all_order_sequences_fixed {F : Edges 14}
    (h : Relation.ReflTransGen ReticulationOrderStep witness.edges F) : F = witness.edges := by
  sorry

theorem no_separated_reordering {F : Edges 14}
    (h : Relation.ReflTransGen ReticulationOrderStep witness.edges F) :
    ¬ Separated {witness with edges := F} commonCluster := by
  sorry

theorem orchard_states_valid :
    OrchardStateValid (0 : Fin 14) orchard0 ∧
    OrchardStateValid (0 : Fin 14) orchard1 ∧
    OrchardStateValid (0 : Fin 14) orchard2 ∧
    OrchardStateValid (0 : Fin 14) orchard3 ∧
    OrchardStateValid (0 : Fin 14) orchard4 ∧
    OrchardStateValid (0 : Fin 14) orchard5 ∧
    OrchardStateValid (0 : Fin 14) orchard6 := by
  sorry

theorem orchard_complete_reduction :
    Relation.ReflTransGen (OrchardStep (0 : Fin 14)) orchard0 orchard6 := by
  sorry

theorem witness_is_orchard :
    IsOrchard witness.root (witness.edges, Finset.univ.image witness.leaf) := by
  sorry

theorem at_least_two_reticulations {n k : ℕ} (N : Network n k 5)
    (hdisplay : ∀ i : Fin 3, ∃ s : Switch k, display N s = inputTrees i) : 2 ≤ k := by
  sorry

theorem exact_network_optimum (we wr : ℕ) :
    IsLeast {z : ℕ | ∃ n k : ℕ, ∃ N : Network n k 5,
      Valid N ∧ networkCost N inputTrees we wr = z}
      (min (4 * we) (2 * wr)) := by
  sorry

theorem source_optimal_iff (we wr : ℕ) :
    (∀ n k : ℕ, ∀ N : Network n k 5, Valid N →
      networkCost witness inputTrees we wr ≤ networkCost N inputTrees we wr) ↔
      wr ≤ 2 * we := by
  sorry

theorem separated_optimum (we wr : ℕ) :
    IsLeast {z : ℕ | ∃ n k : ℕ, ∃ N : Network n k 5,
      Valid N ∧ ReticulationVisible N ∧ Separated N commonCluster ∧
      networkCost N inputTrees we wr = z}
      (min (4 * we) (2 * wr)) := by
  sorry

theorem consensus_nearest {n k : ℕ} (N : Network n k 5) (we wr : ℕ) (hw : 0 < we)
    (ho : networkCost N inputTrees we wr = min (4 * we) (2 * wr))
    (C : Finset (Fin 5)) (hc : ∀ j : Fin 3, C ∈ inputTrees j)
    (i : Fin 3) (t : Switch k)
    (ht : embeddingCost N (inputTrees i) = rf (inputTrees i) (display N t)) :
    C ∈ display N t := by
  sorry

end VisibleObstructionChallenge
