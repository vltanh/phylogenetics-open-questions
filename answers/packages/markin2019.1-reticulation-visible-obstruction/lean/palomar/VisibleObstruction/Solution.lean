module

public import VisibleObstruction.Consensus
public import VisibleObstruction.Rigidity

@[expose] public section
namespace VisibleObstructionChallenge
open VisibleObstruction

theorem witness_valid : Valid witness := by
  exact VisibleObstruction.witness_valid

theorem witness_reticulation_visible : ReticulationVisible witness := by
  exact VisibleObstruction.witness_reticulation_visible

theorem exactly_two_reticulations :
    ((Finset.univ : Finset (Fin 14)).filter (IsRetic witness.edges)).card = 2 := by
  exact VisibleObstruction.exactly_two_reticulations

theorem witness_not_tree_child :
    ∃ v : Fin 14, (children witness.edges v).Nonempty ∧
      ∀ w ∈ children witness.edges v, IsRetic witness.edges w := by
  exact VisibleObstruction.witness_not_tree_child

theorem witness_display (s : Switch 2) : display witness s = displayTable s := by
  exact VisibleObstruction.witness_display s

theorem witness_displays_inputs (i : Fin 3) :
    display witness (chosenSwitches i) = inputTrees i := by
  exact VisibleObstruction.witness_displays_inputs i

theorem common_cluster_in_inputs : ∀ i : Fin 3, commonCluster ∈ inputTrees i := by
  exact VisibleObstruction.common_cluster_in_inputs

theorem distinct_inputs : Function.Injective inputTrees := by
  exact VisibleObstruction.distinct_inputs

theorem input_rf_distances :
    rf (inputTrees 0) (inputTrees 1) = 2 ∧
    rf (inputTrees 0) (inputTrees 2) = 4 ∧
    rf (inputTrees 1) (inputTrees 2) = 2 := by
  exact VisibleObstruction.input_rf_distances

theorem display_count_bound {n k l : ℕ} (N : Network n k l) :
    ((Finset.univ : Finset (Switch k)).image (display N)).card ≤ 2 ^ k := by
  exact VisibleObstruction.display_count_bound N

theorem rf_triangle {l : ℕ} (A B C : Clades l) :
    rf A C ≤ rf A B + rf C B := by
  exact VisibleObstruction.rf_triangle A B C

theorem zero_bit_error_lower {l : ℕ} (F : (Fin 0 → Bool) → Clades l)
    (Q : Fin 3 → Clades l) (s : Fin 3 → (Fin 0 → Bool))
    (h02 : rf (Q 0) (Q 2) = 4) :
    4 ≤ chosenError F Q s := by
  exact VisibleObstruction.zero_bit_error_lower F Q s h02

theorem one_bit_error_lower {l : ℕ} (F : (Fin 1 → Bool) → Clades l)
    (Q : Fin 3 → Clades l) (s : Fin 3 → (Fin 1 → Bool))
    (h01 : 2 ≤ rf (Q 0) (Q 1))
    (h02 : 2 ≤ rf (Q 0) (Q 2))
    (h12 : 2 ≤ rf (Q 1) (Q 2)) :
    2 ≤ chosenError F Q s := by
  exact VisibleObstruction.one_bit_error_lower F Q s h01 h02 h12

theorem weighted_lower {l k : ℕ} (F : (Fin k → Bool) → Clades l)
    (Q : Fin 3 → Clades l) (s : Fin 3 → (Fin k → Bool))
    (we wr : ℕ) (h02 : rf (Q 0) (Q 2) = 4)
    (h01 : 2 ≤ rf (Q 0) (Q 1)) (h12 : 2 ≤ rf (Q 1) (Q 2)) :
    min (4 * we) (2 * wr) ≤ we * chosenError F Q s + wr * k := by
  exact VisibleObstruction.weighted_lower F Q s we wr h02 h01 h12

theorem witness_not_separated : ¬ Separated witness commonCluster := by
  exact VisibleObstruction.witness_not_separated

theorem no_long_order_path {m : ℕ} (hm : 2 ≤ m) (p : Fin m → Fin 14) :
    ¬ OrderPath witness.edges p := by
  exact VisibleObstruction.no_long_order_path hm p

theorem all_order_sequences_fixed {F : Edges 14}
    (h : Relation.ReflTransGen ReticulationOrderStep witness.edges F) : F = witness.edges := by
  exact VisibleObstruction.all_order_sequences_fixed h

theorem no_separated_reordering {F : Edges 14}
    (h : Relation.ReflTransGen ReticulationOrderStep witness.edges F) :
    ¬ Separated {witness with edges := F} commonCluster := by
  exact VisibleObstruction.no_separated_reordering h

theorem orchard_states_valid :
    OrchardStateValid (0 : Fin 14) orchard0 ∧
    OrchardStateValid (0 : Fin 14) orchard1 ∧
    OrchardStateValid (0 : Fin 14) orchard2 ∧
    OrchardStateValid (0 : Fin 14) orchard3 ∧
    OrchardStateValid (0 : Fin 14) orchard4 ∧
    OrchardStateValid (0 : Fin 14) orchard5 ∧
    OrchardStateValid (0 : Fin 14) orchard6 := by
  exact VisibleObstruction.orchard_states_valid

theorem orchard_complete_reduction :
    Relation.ReflTransGen (OrchardStep (0 : Fin 14)) orchard0 orchard6 := by
  exact VisibleObstruction.orchard_complete_reduction

theorem witness_is_orchard :
    IsOrchard witness.root (witness.edges, Finset.univ.image witness.leaf) := by
  exact VisibleObstruction.witness_is_orchard

theorem networkCost_attained {n k l : ℕ} (N : Network n k l)
    (Q : Fin 3 → Clades l) (we wr : ℕ) :
    ∃ s : Fin 3 → Switch k, networkCost N Q we wr = score N Q s we wr := by
  exact VisibleObstruction.networkCost_attained N Q we wr

theorem at_least_two_reticulations {n k : ℕ} (N : Network n k 5)
    (hdisplay : ∀ i : Fin 3, ∃ s : Switch k, display N s = inputTrees i) : 2 ≤ k := by
  exact VisibleObstruction.at_least_two_reticulations N hdisplay

theorem exact_network_optimum (we wr : ℕ) :
    IsLeast {z : ℕ | ∃ n k : ℕ, ∃ N : Network n k 5,
      Valid N ∧ networkCost N inputTrees we wr = z}
      (min (4 * we) (2 * wr)) := by
  exact VisibleObstruction.exact_network_optimum we wr

theorem source_optimal_iff (we wr : ℕ) :
    (∀ n k : ℕ, ∀ N : Network n k 5, Valid N →
      networkCost witness inputTrees we wr ≤ networkCost N inputTrees we wr) ↔
      wr ≤ 2 * we := by
  exact VisibleObstruction.source_optimal_iff we wr

theorem unit_weight_counterexample :
    Valid witness ∧ ReticulationVisible witness ∧
    (∀ i : Fin 3, commonCluster ∈ inputTrees i) ∧
    (∀ i : Fin 3, display witness (chosenSwitches i) = inputTrees i) ∧
    score witness inputTrees chosenSwitches 1 1 = 2 ∧
    (∀ n k : ℕ, ∀ N : Network n k 5, ∀ s : Fin 3 → Switch k,
      2 ≤ score N inputTrees s 1 1) ∧
    ¬ Separated witness commonCluster := by
  exact VisibleObstruction.unit_weight_counterexample

theorem essential_incoming (j : Fin 2) (b : Bool) :
    ∃ i : Fin 3, ∀ s : Switch 2, display witness s = inputTrees i →
      (witness.parent j b, witness.retic j) ∈ switching witness s := by
  exact VisibleObstruction.essential_incoming j b

theorem rigid_optimum (we wr : ℕ) (h : wr ≤ 2 * we) :
    Valid witness ∧ ReticulationVisible witness ∧
    IsOrchard witness.root (witness.edges, Finset.univ.image witness.leaf) ∧
    (∀ i : Fin 3, commonCluster ∈ inputTrees i) ∧
    (∀ i : Fin 3, display witness (chosenSwitches i) = inputTrees i) ∧
    (∀ j : Fin 2, ∀ b : Bool, ∃ i : Fin 3, ∀ s : Switch 2,
      display witness s = inputTrees i →
        (witness.parent j b, witness.retic j) ∈ switching witness s) ∧
    (∀ n k : ℕ, ∀ N : Network n k 5, Valid N →
      networkCost witness inputTrees we wr ≤ networkCost N inputTrees we wr) ∧
    (∀ F : Edges 14, Relation.ReflTransGen ReticulationOrderStep witness.edges F →
      ¬ Separated {witness with edges := F} commonCluster) := by
  exact VisibleObstruction.rigid_optimum we wr h

theorem separated_optimum (we wr : ℕ) :
    IsLeast {z : ℕ | ∃ n k : ℕ, ∃ N : Network n k 5,
      Valid N ∧ ReticulationVisible N ∧ Separated N commonCluster ∧
      networkCost N inputTrees we wr = z}
      (min (4 * we) (2 * wr)) := by
  exact VisibleObstruction.separated_optimum we wr

theorem consensus_nearest {n k : ℕ} (N : Network n k 5) (we wr : ℕ) (hw : 0 < we)
    (ho : networkCost N inputTrees we wr = min (4 * we) (2 * wr))
    (C : Finset (Fin 5)) (hc : ∀ j : Fin 3, C ∈ inputTrees j)
    (i : Fin 3) (t : Switch k)
    (ht : embeddingCost N (inputTrees i) = rf (inputTrees i) (display N t)) :
    C ∈ display N t := by
  exact VisibleObstruction.consensus_nearest N we wr hw ho C hc i t ht

theorem vote_sum {m l k : ℕ} (Q : Fin m → Clades l) (s : Fin m → Switch k)
    (F : Switch k → Clades l) :
    (∑ i, rf (Q i) (F (s i))) =
      ∑ u, ∑ C, if C ∈ F u then votes Q s u C false else votes Q s u C true := by
  exact VisibleObstruction.vote_sum Q s F

theorem majority_exact {m l k : ℕ} (Q : Fin m → Clades l) (s : Fin m → Switch k) :
    (∑ i, rf (Q i) (majority Q s (s i))) = relaxedError Q s := by
  exact VisibleObstruction.majority_exact Q s

theorem omissions_paid {m l k : ℕ} (Q : Fin m → Clades l) (s : Fin m → Switch k)
    (F : Switch k → Clades l) :
    relaxedError Q s + misses Q s F ≤ ∑ i, rf (Q i) (F (s i)) := by
  exact VisibleObstruction.omissions_paid Q s F

theorem best_decoder {m l : ℕ} (Q : Fin m → Clades l) (k : ℕ) :
    IsLeast {r : ℕ | ∃ (s : Fin m → Switch k) (F : Switch k → Clades l),
      r = ∑ i, rf (Q i) (F (s i))} (bestBound Q k) := by
  exact VisibleObstruction.best_decoder Q k

theorem nearest_budget {n m l k : ℕ} (N : Network n k l) (Q : Fin m → Clades l)
    (s : Fin m → Switch k)
    (e : ∀ i, embeddingCost N (Q i) = rf (Q i) (display N (s i))) :
    bestBound Q k + misses Q s (display N) ≤ ∑ i, embeddingCost N (Q i) := by
  exact VisibleObstruction.nearest_budget N Q s e

theorem tight_consensus {n m l k : ℕ} (N : Network n k l) (Q : Fin m → Clades l)
    (e : (∑ i, embeddingCost N (Q i)) = bestBound Q k)
    (C : Finset (Fin l)) (a : ∀ i, C ∈ Q i) (i : Fin m) (t : Switch k)
    (p : embeddingCost N (Q i) = rf (Q i) (display N t)) :
    C ∈ display N t := by
  exact VisibleObstruction.tight_consensus N Q e C a i t p

end VisibleObstructionChallenge
