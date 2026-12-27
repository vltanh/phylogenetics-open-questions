module

public import ReticulateTargets

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargetsChallenge
open ReticulateTargets ReticulateTargets.Network

theorem target_form (N M : Network) (b : N.Binary) :
    Subnetwork N M ↔ ∃ T, N.Display T ∧ IsoOnLeaves T M := by
  exact Proof.target_form N M b

theorem row_bound (N : Network) (S : List Pair) (m : MinimalReduction N S) :
    S.length ≤ N.arcs.card := by
  exact Proof.row_bound N S m

theorem exact_search (N : Network) (h : N.Binary) (q : Family) (surv tc : Bool) (k : ℕ) :
    feasible N surv tc k (N.queries q) ↔
    ∃ F, N.Covers q F surv tc ∧ F.card ≤ k := by
  exact Proof.exact_search N h q surv tc k

theorem pivot_rule (N : Network) (surv tc : Bool) (k : ℕ)
    (T : Finset Network) (M : Network) (hm : M ∈ T) :
    feasible N surv tc (k+1) T ↔
    ∃ S ∈ N.candidates tc, Reduced N M S surv ∧ feasible N surv tc k (residual N S T surv) := by
  exact Proof.pivot_rule N surv tc k T M hm

theorem unrestricted_finite (N : Network) (h : N.Binary) (q : Family) (surv tc : Bool) :
    (∃ F, N.Covers q F surv tc) ↔
      ∀ M ∈ N.queries q, ∃ S ∈ N.candidates tc, Reduced N M S surv := by
  exact Proof.unrestricted_finite N h q surv tc

theorem exact_minimum (N : Network) (h : N.Binary) (surv tc : Bool) (k : ℕ) :
    Optimal N surv tc k ↔
    feasible N surv tc k (N.queries .all) ∧
      ∀ j < k, ¬ feasible N surv tc j (N.queries .all) := by
  exact Proof.exact_minimum N h surv tc k

theorem decision_spec (N : Network) (h : N.Binary) (q : Family) (s tc : Bool) (k : ℕ) :
    N.test q s tc k = true ↔ ∃ F, N.Covers q F s tc ∧ F.card ≤ k := by
  exact Proof.decision_spec N h q s tc k

theorem search_limit (N : Network) (h : N.Binary) (q : Family) (s tc : Bool) :
    N.test q s tc (N.eligible tc).card = true ↔ ∃ F, N.Covers q F s tc := by
  exact Proof.search_limit N h q s tc

theorem isolate (B H : Network) (x : ℕ) (b : B.Binary) (k : H.Binary)
    (l : B.Link x H) (S : List Pair) (m : MinimalReduction (B.fill x H) S) :
    ∃ I O, MinimalReduction H I ∧ MinimalReduction B O ∧
      (TreeChildSequence S → TreeChildSequence I ∧ TreeChildSequence O) ∧ Matches B H x S I O := by
  exact Proof.isolate B H x b k l S m

theorem combine (B H : Network) (x : ℕ) (b : B.Binary) (k : H.Binary) (l : B.Link x H)
    (I O : List Pair) (i : MinimalReduction H I) (o : MinimalReduction B O) :
    ∃ S, MinimalReduction (B.fill x H) S ∧
      (TreeChildSequence I → TreeChildSequence O → TreeChildSequence S) ∧ Matches B H x S I O := by
  exact Proof.combine B H x b k l I O i o

theorem level_one_targets_tree_child (N M : Network) (hN : LevelOne N) (hM : Subnetwork N M) :
    LevelOne M ∧ M.TreeChild ∧ ∃ S : List Pair, MinimalReduction M S ∧ TreeChildSequence S := by
  exact Proof.level_one_targets_tree_child N M hN hM

theorem level_one_families (N : Network) (h : LevelOne N) (q : Family)
    (F : Finset (List Pair)) (s tc : Bool) : N.Covers q F s tc ↔ Cover N F s tc := by
  exact Proof.level_one_families N h q F s tc

theorem nonterminal_obstruction (N : Network) (hN : LevelOne N) (hwide : ¬ShortArms N) :
    ∃ M : Network, Subnetwork N M ∧ M.leaves.card = 2 ∧ M.reticulations.card = 1 ∧
      ∀ S : List Pair, MinimalReduction N S → ¬Reduced N M S false := by
  exact Proof.nonterminal_obstruction N hN hwide

theorem short_arm_common_survivor (N M : Network) (hN : LevelOne N)
    (hshort : ShortArms N) (hM : Subnetwork N M) :
    ∃ S : List Pair, MinimalReduction N S ∧ Reduced N M S true := by
  exact Proof.short_arm_common_survivor N M hN hshort hM

theorem finite_orchard_subnetwork_cover (N : Network) (hN : LevelOne N) :
    FiniteCover N false ↔ ShortArms N := by
  exact Proof.finite_orchard_subnetwork_cover N hN

theorem finite_tcs_subnetwork_cover (N : Network) (hN : LevelOne N) :
    FiniteCover N true ↔ N.reticulations = ∅ ∨ RootTriangleOnly N := by
  exact Proof.finite_tcs_subnetwork_cover N hN

theorem tcs_subnetwork_obstruction (N : Network) (hN : LevelOne N)
    (hretic : N.reticulations ≠ ∅) (hbad : ¬RootTriangleOnly N) :
    ∃ M : Network, Subnetwork N M ∧ M.leaves.card = 2 ∧
      ∀ S : List Pair, MinimalReduction N S → TreeChildSequence S → ¬Reduced N M S false := by
  exact Proof.tcs_subnetwork_obstruction N hN hretic hbad

theorem equal_finite_subnetwork_optima (N : Network) (hN : LevelOne N)
    (hgood : N.reticulations = ∅ ∨ RootTriangleOnly N) :
    ∃ k : ℕ, Optimal N false false k ∧ Optimal N false true k := by
  exact Proof.equal_finite_subnetwork_optima N hN hgood

theorem tcs_survival_obstruction (N : Network) (b : N.Binary) (t : N.reticulations ≠ ∅) :
    ∃ y ∈ N.leaves, ∀ S, MinimalReduction N S → TreeChildSequence S →
      ¬Reduced N ⟨y,∅⟩ S true := by
  exact Proof.tcs_survival_obstruction N b t

theorem tcs_survival (N : Network) (b : N.Binary) (q : Family) :
    (∃ F, N.Covers q F true true) ↔ N.Tree := by
  exact Proof.tcs_survival N b q

theorem tcs_survival_value (N : Network) (b : N.Binary) (k : ℕ) :
    Optimal N true true k ↔ N.Tree ∧ Optimal N true false k := by
  exact Proof.tcs_survival_value N b k

theorem short_shape_values (P : Shape) (hids : P.vertices.Nodup) (hP : P.Short) :
    Optimal P.graph true false P.survivalCost ∧ Optimal P.graph false false P.ordinaryCost := by
  exact Proof.short_shape_values P hids hP

theorem survival_fork_triangle (P : Shape) (hids : P.vertices.Nodup)
    (hP : P.OnlyTriangles) : Optimal P.graph true false P.weight := by
  exact Proof.survival_fork_triangle P hids hP

theorem exact_subnetwork_cover_value (P : Shape) (hids : P.vertices.Nodup)
    (hP : P.ValueDomain) : Optimal P.graph false false P.subnetworkValue := by
  exact Proof.exact_subnetwork_cover_value P hids hP

theorem level_one_values (N : Network) (h : LevelOne N) (s : ShortArms N) :
    ∃ P : Shape, P.vertices.Nodup ∧ P.Short ∧ P.graph = N ∧
      Optimal N true false P.survivalCost ∧ Optimal N false false P.ordinaryCost := by
  exact Proof.level_one_values N h s

theorem stuck_display (N : Network) (h : N.Binary) (hi : ¬LevelOne N) :
    ∃ M : Network, Subnetwork N M ∧ M.arcs ≠ ∅ ∧ (∀ p, M.pick p = M) ∧
      (∀ S, (M.reduce S).arcs ≠ ∅) ∧ ¬M.TreeChild := by
  exact Proof.stuck_display N h hi

theorem hereditary_iff (N : Network) (h : N.Binary) :
    ((∀ M, Subnetwork N M → ∃ S, MinimalReduction M S) ↔ LevelOne N) ∧
    ((∀ M, Subnetwork N M → M.TreeChild) ↔ LevelOne N) := by
  exact Proof.hereditary_iff N h

theorem full_classification (N : Network) (h : N.Binary) :
    (FiniteCover N false ↔ LevelOne N ∧ ShortArms N) ∧
    ((∃ F, Cover N F true false) ↔ LevelOne N ∧ ShortArms N) ∧
    (FiniteCover N true ↔ N.reticulations = ∅ ∨ RootTriangleOnly N) := by
  exact Proof.full_classification N h

end ReticulateTargetsChallenge
