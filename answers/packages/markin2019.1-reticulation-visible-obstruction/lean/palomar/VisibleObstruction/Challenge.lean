module

public import VisibleObstruction.VoteDefs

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

theorem zero_bit_error_lower {l : ℕ} (F : (Fin 0 → Bool) → Clades l)
    (Q : Fin 3 → Clades l) (s : Fin 3 → (Fin 0 → Bool))
    (h02 : rf (Q 0) (Q 2) = 4) :
    4 ≤ chosenError F Q s := by
  sorry

theorem one_bit_error_lower {l : ℕ} (F : (Fin 1 → Bool) → Clades l)
    (Q : Fin 3 → Clades l) (s : Fin 3 → (Fin 1 → Bool))
    (h01 : 2 ≤ rf (Q 0) (Q 1))
    (h02 : 2 ≤ rf (Q 0) (Q 2))
    (h12 : 2 ≤ rf (Q 1) (Q 2)) :
    2 ≤ chosenError F Q s := by
  sorry

theorem weighted_lower {l k : ℕ} (F : (Fin k → Bool) → Clades l)
    (Q : Fin 3 → Clades l) (s : Fin 3 → (Fin k → Bool))
    (we wr : ℕ) (h02 : rf (Q 0) (Q 2) = 4)
    (h01 : 2 ≤ rf (Q 0) (Q 1)) (h12 : 2 ≤ rf (Q 1) (Q 2)) :
    min (4 * we) (2 * wr) ≤ we * chosenError F Q s + wr * k := by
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

theorem networkCost_attained {n k l : ℕ} (N : Network n k l)
    (Q : Fin 3 → Clades l) (we wr : ℕ) :
    ∃ s : Fin 3 → Switch k, networkCost N Q we wr = score N Q s we wr := by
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

theorem unit_weight_counterexample :
    Valid witness ∧ ReticulationVisible witness ∧
    (∀ i : Fin 3, commonCluster ∈ inputTrees i) ∧
    (∀ i : Fin 3, display witness (chosenSwitches i) = inputTrees i) ∧
    score witness inputTrees chosenSwitches 1 1 = 2 ∧
    (∀ n k : ℕ, ∀ N : Network n k 5, ∀ s : Fin 3 → Switch k,
      2 ≤ score N inputTrees s 1 1) ∧
    ¬ Separated witness commonCluster := by
  sorry

theorem essential_incoming (j : Fin 2) (b : Bool) :
    ∃ i : Fin 3, ∀ s : Switch 2, display witness s = inputTrees i →
      (witness.parent j b, witness.retic j) ∈ switching witness s := by
  sorry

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

theorem vote_sum {m l k : ℕ} (Q : Fin m → Clades l) (s : Fin m → Switch k)
    (F : Switch k → Clades l) :
    (∑ i, rf (Q i) (F (s i))) =
      ∑ u, ∑ C, if C ∈ F u then votes Q s u C false else votes Q s u C true := by
  sorry

theorem majority_exact {m l k : ℕ} (Q : Fin m → Clades l) (s : Fin m → Switch k) :
    (∑ i, rf (Q i) (majority Q s (s i))) = relaxedError Q s := by
  sorry

theorem omissions_paid {m l k : ℕ} (Q : Fin m → Clades l) (s : Fin m → Switch k)
    (F : Switch k → Clades l) :
    relaxedError Q s + misses Q s F ≤ ∑ i, rf (Q i) (F (s i)) := by
  sorry

theorem best_decoder {m l : ℕ} (Q : Fin m → Clades l) (k : ℕ) :
    IsLeast {r : ℕ | ∃ (s : Fin m → Switch k) (F : Switch k → Clades l),
      r = ∑ i, rf (Q i) (F (s i))} (bestBound Q k) := by
  sorry

theorem nearest_budget {n m l k : ℕ} (N : Network n k l) (Q : Fin m → Clades l)
    (s : Fin m → Switch k)
    (e : ∀ i, embeddingCost N (Q i) = rf (Q i) (display N (s i))) :
    bestBound Q k + misses Q s (display N) ≤ ∑ i, embeddingCost N (Q i) := by
  sorry

theorem tight_consensus {n m l k : ℕ} (N : Network n k l) (Q : Fin m → Clades l)
    (e : (∑ i, embeddingCost N (Q i)) = bestBound Q k)
    (C : Finset (Fin l)) (a : ∀ i, C ∈ Q i) (i : Fin m) (t : Switch k)
    (p : embeddingCost N (Q i) = rf (Q i) (display N t)) :
    C ∈ display N t := by
  sorry

end VisibleObstructionChallenge
