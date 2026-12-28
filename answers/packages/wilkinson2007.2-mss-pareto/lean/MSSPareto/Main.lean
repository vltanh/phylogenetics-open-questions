import MSSPareto.Certificate

namespace MSSPareto

theorem all_tree_gap (t : Tree) (ht : Candidate t) :
    clusters t = target ∨ 56 ≤ score (clusters t) :=
  table_gap (clusters t) (candidate_covered t ht)

/-- The unique optimum is a topology, independent of child ordering and
of redundant binary refinement presentations of multifurcations. -/
theorem exact_optimizer (t : Tree) (ht : Candidate t) :
    54 ≤ score (clusters t) ∧
      (score (clusters t) = 54 ↔ clusters t = target) := by
  rcases all_tree_gap t ht with h | h
  · rw [h, target_scores.1]
    simp
  · constructor
    · omega
    · constructor
      · intro heq
        omega
      · intro heq
        rw [heq, target_scores.1] at h
        omega

theorem rooted_exact_optimizer (t : Tree) (ht : Candidate t) :
    36 ≤ rootedScore (clusters t) ∧
      (rootedScore (clusters t) = 36 ↔ clusters t = target) := by
  rcases table_rooted_gap (clusters t) (candidate_covered t ht) with h | h
  · rw [h, target_scores.2]
    simp
  · constructor
    · omega
    · constructor
      · intro heq
        omega
      · intro heq
        rw [heq, target_scores.2] at h
        omega

/-- Three equally weighted binary inputs unanimously display 01|2, but their
unique MSS optimum displays its contradictory resolution 02|1. -/
theorem pareto_counterexample :
    Candidate inputA ∧ Candidate inputB ∧ Candidate inputC ∧ Candidate witness ∧
    Displays (clusters inputA) 0 1 2 ∧ Displays (clusters inputB) 0 1 2 ∧
    Displays (clusters inputC) 0 1 2 ∧
    score (clusters witness) = 54 ∧ Displays (clusters witness) 0 2 1 ∧
    (∀ t : Tree, Candidate t →
      (score (clusters t) = 54 ↔ clusters t = clusters witness)) := by
  refine ⟨concrete_candidates.1, concrete_candidates.2.1,
    concrete_candidates.2.2.1, concrete_candidates.2.2.2.1,
    concrete_relationships.1, concrete_relationships.2.1,
    concrete_relationships.2.2.1, ?_, ?_, ?_⟩
  · rw [concrete_clusters.2.2.2.1]
    exact target_scores.1
  · rw [concrete_clusters.2.2.2.1]
    exact concrete_relationships.2.2.2.1
  · intro t ht
    rw [concrete_clusters.2.2.2.1]
    exact (exact_optimizer t ht).2

/-- Strict consensus does not remove the contradiction: every optimum has
the cluster {0,2}. -/
theorem starred_counterexample : StarDisplays 0 2 1 ∧
    ¬ Displays (clusters inputA) 0 2 1 ∧
    ¬ Displays (clusters inputB) 0 2 1 ∧
    ¬ Displays (clusters inputC) 0 2 1 := by
  refine ⟨?_, concrete_relationships.2.2.2.2.2.1,
    concrete_relationships.2.2.2.2.2.2.1,
    concrete_relationships.2.2.2.2.2.2.2⟩
  refine ⟨5, ?_, by decide, by decide, by decide⟩
  intro t ht hscore
  rw [(exact_optimizer t ht).2.mp hscore]
  decide

theorem target_distance_bound (t : Tree) (ht : Candidate t) :
    l1 (clusters t) target ≤ 42 :=
  table_target_distance (clusters t) (candidate_covered t ht)

end MSSPareto
