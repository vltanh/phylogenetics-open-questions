module

public import CassThreeTrees.Correspondence
public import CassThreeTrees.Hierarchies
public import CassThreeTrees.Defs

@[expose] public section
namespace CassThreeTrees

section

open Finset

theorem input_trees : labelledInputs := by
  unfold labelledInputs inputFor
  decide +kernel

theorem three_tree_gap (p : Policy) :
    labelledInputs ∧ singleComponent ∧
    (∀ k : Fin 4, hierarchyChecks k.val initial = true) ∧
    fullCertificate figureNetwork figureLeaves 3 ∧
    (∀ G S r L, Represents G S r L → ¬LevelAtMost G S 2) ∧
    (∀ k, (∃ q g, CassRun p k initial q g) → 4 ≤ k) ∧
    (∃ q, CassRun p 4 initial q finalDiagram) ∧
    cleanCheck finalDiagram 5 finalOrder = true ∧ fullCertificate outNetwork outLeaves 4 := by
  obtain ⟨neg,pos⟩ := minimum_budget p
  refine ⟨input_trees,single_tangled_component,exact_hierarchies,optimal_level_is_three.1,
    optimal_level_is_three.2,?_,pos⟩
  intro k result
  by_contra h
  exact neg k (by omega) result

end

end CassThreeTrees
