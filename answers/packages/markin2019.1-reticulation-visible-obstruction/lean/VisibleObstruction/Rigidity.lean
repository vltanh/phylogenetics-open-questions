module
public import VisibleObstruction.Main

@[expose] public section
namespace VisibleObstruction

set_option maxHeartbeats 2000000 in
theorem essential_incoming (j : Fin 2) (b : Bool) :
    ∃ i : Fin 3, ∀ s : Switch 2, display witness s = inputTrees i →
      (witness.parent j b, witness.retic j) ∈ switching witness s := by
  have tab : ∀ a : Fin 2, ∀ c : Bool, ∃ i : Fin 3, ∀ s : Switch 2,
      displayTable s = inputTrees i → (witness.parent a c, witness.retic a) ∈
        switching witness s := by decide
  simp only [witness_display]
  exact tab j b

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
  exact ⟨witness_valid, witness_reticulation_visible, witness_is_orchard,
    common_cluster_in_inputs, witness_displays_inputs, essential_incoming,
    (source_optimal_iff we wr).2 h, fun _ => no_separated_reordering⟩

end VisibleObstruction
