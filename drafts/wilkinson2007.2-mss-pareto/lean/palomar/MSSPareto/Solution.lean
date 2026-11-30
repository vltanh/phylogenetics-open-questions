import MSSPareto.Weights

namespace MSSParetoChallenge
open MSSPareto

theorem all_tree_gap (t : Tree) (ht : Candidate t) :
    clusters t = target ∨ 56 ≤ score (clusters t) := by
  exact MSSPareto.all_tree_gap t ht

theorem exact_optimizer (t : Tree) (ht : Candidate t) :
    54 ≤ score (clusters t) ∧
      (score (clusters t) = 54 ↔ clusters t = target) := by
  exact MSSPareto.exact_optimizer t ht

theorem pareto_counterexample :
    Candidate inputA ∧ Candidate inputB ∧ Candidate inputC ∧ Candidate witness ∧
    Displays (clusters inputA) 0 1 2 ∧ Displays (clusters inputB) 0 1 2 ∧
    Displays (clusters inputC) 0 1 2 ∧
    score (clusters witness) = 54 ∧ Displays (clusters witness) 0 2 1 ∧
    (∀ t : Tree, Candidate t →
      (score (clusters t) = 54 ↔ clusters t = clusters witness)) := by
  exact MSSPareto.pareto_counterexample

theorem starred_counterexample : StarDisplays 0 2 1 ∧
    ¬ Displays (clusters inputA) 0 2 1 ∧
    ¬ Displays (clusters inputB) 0 2 1 ∧
    ¬ Displays (clusters inputC) 0 2 1 := by
  exact MSSPareto.starred_counterexample

theorem rooted_exact_optimizer (t : Tree) (ht : Candidate t) :
    36 ≤ rootedScore (clusters t) ∧
      (rootedScore (clusters t) = 36 ↔ clusters t = target) := by
  exact MSSPareto.rooted_exact_optimizer t ht

theorem exact_weight_cone (a b c : ℝ) : IsMinimizer a b c ↔ InCone a b c := by
  exact MSSPareto.exact_weight_cone a b c

theorem exact_unique_weight_cone (a b c : ℝ) :
    IsUniqueMinimizer a b c ↔ InsideCone a b c := by
  exact MSSPareto.exact_unique_weight_cone a b c

theorem target_distance_bound (t : Tree) (ht : Candidate t) :
    l1 (clusters t) target ≤ 42 := by
  exact MSSPareto.target_distance_bound t ht

end MSSParetoChallenge
