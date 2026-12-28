import SwitchingPruning.Main

namespace SwitchingPruningChallenge

open SwitchingPruning

variable {n m : ℕ} (G : CubicGraph n m)

theorem simultaneous_pruning_iff {V : Type*} (N : RankedNetwork V)
    (L S : Set V) (hL : L.Nonempty) :
    (∃ p : Switching N, Prunes p.arc L S) ↔ LeavesReachable N L S := by
  exact SwitchingPruning.simultaneous_pruning_iff N L S hL

theorem unavoidable_vertex_iff {V : Type*} (N : RankedNetwork V)
    (L : Set V) (hL : L.Nonempty) (v : V) :
    (∀ p : Switching N, Live p.arc L v) ↔ ¬LeavesReachable N L {v} := by
  exact SwitchingPruning.unavoidable_vertex_iff N L hL v

theorem constructed_binary (hn : 2 ≤ n) : BinaryShape G hn := by
  exact SwitchingPruning.constructed_binary G hn

theorem arc_increases (u v : Node n m) (h : Arc G u v) : nodeRank u < nodeRank v := by
  exact SwitchingPruning.arc_increases G u v h

theorem all_switchings (hn : 2 ≤ n) (E : Node n m → Node n m → Prop) :
    IsSwitching G hn E ↔ ∃ f : Fin m → Bool, E = SelectedArc G f := by
  exact SwitchingPruning.all_switchings G hn E

theorem constructed_root_connected (hn : 2 ≤ n) (v : Node n m) :
    Walk (Arc G) (rootNode hn) v := by
  exact SwitchingPruning.constructed_root_connected G hn v

theorem reticulation_leaf_child (e : Fin m) (u : Node n m) :
    Arc G (.retic e) u ↔ u = .leaf e := by
  exact SwitchingPruning.reticulation_leaf_child G e u

theorem reticulation_visible (hn : 2 ≤ n) (e : Fin m) :
    ¬Walk (AvoidArc (Arc G) {Node.retic e}) (rootNode hn) (.leaf e) := by
  exact SwitchingPruning.reticulation_visible G hn e

theorem mark_reaches_leaf (f : Fin m → Bool) (v : Fin n) (e : Fin m) :
    Walk (SelectedArc G f) (.mark v) (.leaf e) ↔ owner G f e = v := by
  exact SwitchingPruning.mark_reaches_leaf G f v e

theorem survivors_eq_used (f : Fin m → Bool) : survivors G f = used G f := by
  exact SwitchingPruning.survivors_eq_used G f

theorem marked_joint_pruning_iff (hn : 2 ≤ n) (I : Finset (Fin n)) :
    (∃ E : Node n m → Node n m → Prop,
      IsSwitching G hn E ∧ Prunes E (taxonLeaves n m) (markedSet I)) ↔ Independent G I := by
  exact SwitchingPruning.marked_joint_pruning_iff G hn I

theorem survival_budget_iff (w : Fin n → ℕ) (k : ℕ) :
    SurvivalFeasible G w k ↔ CoverFeasible G w k := by
  exact SwitchingPruning.survival_budget_iff G w k

theorem pruning_budget_iff (w : Fin n → ℕ) (k : ℕ) :
    PruningFeasible G w k ↔ IndependentFeasible G w k := by
  exact SwitchingPruning.pruning_budget_iff G w k

theorem minimum_survival_eq_cover (w : Fin n → ℕ) (k : ℕ) :
    IsLeast {q | ∃ f : Fin m → Bool, weight w (survivors G f) = q} k ↔
      IsLeast {q | ∃ C : Finset (Fin n), Cover G C ∧ weight w C = q} k := by
  exact SwitchingPruning.minimum_survival_eq_cover G w k

theorem maximum_pruning_eq_independent (w : Fin n → ℕ) (k : ℕ) :
    IsGreatest {q | ∃ f : Fin m → Bool, weight w (prunedMarks G f) = q} k ↔
      IsGreatest {q | ∃ I : Finset (Fin n), Independent G I ∧ weight w I = q} k := by
  exact SwitchingPruning.maximum_pruning_eq_independent G w k

theorem survival_ratio_transfer (w : Fin n → ℕ) (p q z : ℕ) :
    (∃ f : Fin m → Bool, q * weight w (survivors G f) ≤ p * z) ↔
      ∃ C : Finset (Fin n), Cover G C ∧ q * weight w C ≤ p * z := by
  exact SwitchingPruning.survival_ratio_transfer G w p q z

theorem pruning_ratio_transfer (w : Fin n → ℕ) (p q z : ℕ) :
    (∃ f : Fin m → Bool, q * z ≤ p * weight w (prunedMarks G f)) ↔
      ∃ I : Finset (Fin n), Independent G I ∧ q * z ≤ p * weight w I := by
  exact SwitchingPruning.pruning_ratio_transfer G w p q z

end SwitchingPruningChallenge
