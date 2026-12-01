import SwitchingPruning.Defs

namespace SwitchingPruningChallenge

open SwitchingPruning

variable {n m : ℕ} (G : CubicGraph n m)

theorem simultaneous_pruning_iff {V : Type*} (N : RankedNetwork V)
    (L S : Set V) (hL : L.Nonempty) :
    (∃ p : Switching N, Prunes p.arc L S) ↔ LeavesReachable N L S := by
  sorry

theorem unavoidable_vertex_iff {V : Type*} (N : RankedNetwork V)
    (L : Set V) (hL : L.Nonempty) (v : V) :
    (∀ p : Switching N, Live p.arc L v) ↔ ¬LeavesReachable N L {v} := by
  sorry

theorem constructed_binary (hn : 2 ≤ n) : BinaryShape G hn := by
  sorry

theorem arc_increases (u v : Node n m) (h : Arc G u v) : nodeRank u < nodeRank v := by
  sorry

theorem all_switchings (hn : 2 ≤ n) (E : Node n m → Node n m → Prop) :
    IsSwitching G hn E ↔ ∃ f : Fin m → Bool, E = SelectedArc G f := by
  sorry

theorem constructed_root_connected (hn : 2 ≤ n) (v : Node n m) :
    Walk (Arc G) (rootNode hn) v := by
  sorry

theorem reticulation_leaf_child (e : Fin m) (u : Node n m) :
    Arc G (.retic e) u ↔ u = .leaf e := by
  sorry

theorem reticulation_visible (hn : 2 ≤ n) (e : Fin m) :
    ¬Walk (AvoidArc (Arc G) {Node.retic e}) (rootNode hn) (.leaf e) := by
  sorry

theorem mark_reaches_leaf (f : Fin m → Bool) (v : Fin n) (e : Fin m) :
    Walk (SelectedArc G f) (.mark v) (.leaf e) ↔ owner G f e = v := by
  sorry

theorem survivors_eq_used (f : Fin m → Bool) : survivors G f = used G f := by
  sorry

theorem marked_joint_pruning_iff (hn : 2 ≤ n) (I : Finset (Fin n)) :
    (∃ E : Node n m → Node n m → Prop,
      IsSwitching G hn E ∧ Prunes E (taxonLeaves n m) (markedSet I)) ↔ Independent G I := by
  sorry

theorem survival_budget_iff (w : Fin n → ℕ) (k : ℕ) :
    SurvivalFeasible G w k ↔ CoverFeasible G w k := by
  sorry

theorem pruning_budget_iff (w : Fin n → ℕ) (k : ℕ) :
    PruningFeasible G w k ↔ IndependentFeasible G w k := by
  sorry

theorem minimum_survival_eq_cover (w : Fin n → ℕ) (k : ℕ) :
    IsLeast {q | ∃ f : Fin m → Bool, weight w (survivors G f) = q} k ↔
      IsLeast {q | ∃ C : Finset (Fin n), Cover G C ∧ weight w C = q} k := by
  sorry

theorem maximum_pruning_eq_independent (w : Fin n → ℕ) (k : ℕ) :
    IsGreatest {q | ∃ f : Fin m → Bool, weight w (prunedMarks G f) = q} k ↔
      IsGreatest {q | ∃ I : Finset (Fin n), Independent G I ∧ weight w I = q} k := by
  sorry

theorem survival_ratio_transfer (w : Fin n → ℕ) (p q z : ℕ) :
    (∃ f : Fin m → Bool, q * weight w (survivors G f) ≤ p * z) ↔
      ∃ C : Finset (Fin n), Cover G C ∧ q * weight w C ≤ p * z := by
  sorry

theorem pruning_ratio_transfer (w : Fin n → ℕ) (p q z : ℕ) :
    (∃ f : Fin m → Bool, q * z ≤ p * weight w (prunedMarks G f)) ↔
      ∃ I : Finset (Fin n), Independent G I ∧ q * z ≤ p * weight w I := by
  sorry

end SwitchingPruningChallenge
