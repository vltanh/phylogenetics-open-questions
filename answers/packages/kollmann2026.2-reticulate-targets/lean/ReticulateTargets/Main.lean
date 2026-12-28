module

public import ReticulateTargets.Survival

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets

lemma Factor.matches_all {B H : Network} {x : ℕ} {S I O : List Pair} (h : Factor B x H S I O)
    (b : B.Binary) (k : H.Binary) (l : B.Link x H) : Matches B H x S I O :=
  ⟨fun _ t n => h.skip_ok l b k t n,fun _ u => h.only_ok l b k u,
    fun _ _ t u m n => h.both_ok l b k t u m n⟩

namespace Proof

/-- Pruning and normalized rooted subgraphs (`lem:form`). -/
theorem target_form (N M : Network) (b : N.Binary) :
    Subnetwork N M ↔ ∃ T, N.Display T ∧ IsoOnLeaves T M :=
  Network.sub_iff b

/-- Effective sequence length (`lem:form`). -/
theorem row_bound (N : Network) (S : List Pair) (m : MinimalReduction N S) :
    S.length ≤ N.arcs.card :=
  (Nat.le_add_right _ _).trans (Network.effective_len m.2.1)

/-- Restricting an interleaved row to the two sides of an attachment (`lem:isolation`). -/
theorem isolate (B H : Network) (x : ℕ) (b : B.Binary) (k : H.Binary)
    (l : B.Link x H) (S : List Pair) (m : MinimalReduction (B.fill x H) S) :
    ∃ I O, MinimalReduction H I ∧ MinimalReduction B O ∧
      (TreeChildSequence S → TreeChildSequence I ∧ TreeChildSequence O) ∧ Matches B H x S I O := by
  obtain ⟨I,O,f⟩ := l.factor b k m
  obtain ⟨i,o⟩ := f.rows b k
  exact ⟨_,_,i,o,f.tc b k l,f.matches_all b k l⟩

/-- Composing the rows of an attachment (`lem:isolation`). -/
theorem combine (B H : Network) (x : ℕ) (b : B.Binary) (k : H.Binary) (l : B.Link x H)
    (I O : List Pair) (i : MinimalReduction H I) (o : MinimalReduction B O) :
    ∃ S, MinimalReduction (B.fill x H) S ∧
      (TreeChildSequence I → TreeChildSequence O → TreeChildSequence S) ∧ Matches B H x S I O := by
  have f := compose x k i o
  exact ⟨_,(f.full b k l).1,assemble_tc l k i o,f.matches_all b k l⟩

end Proof

theorem level_one_targets_tree_child (N M : Network) (hN : LevelOne N) (hM : Subnetwork N M) :
    LevelOne M ∧ M.TreeChild ∧ ∃ S : List Pair, MinimalReduction M S ∧ TreeChildSequence S :=
  Proof.level_one_targets_tree_child N M hN hM

theorem nonterminal_obstruction (N : Network) (hN : LevelOne N) (hwide : ¬ShortArms N) :
    ∃ M : Network, Subnetwork N M ∧ M.leaves.card = 2 ∧ M.reticulations.card = 1 ∧
      ∀ S : List Pair, MinimalReduction N S → ¬Reduced N M S false :=
  Proof.nonterminal_obstruction N hN hwide

theorem short_arm_common_survivor (N M : Network) (hN : LevelOne N)
    (hshort : ShortArms N) (hM : Subnetwork N M) :
    ∃ S : List Pair, MinimalReduction N S ∧ Reduced N M S true :=
  Proof.short_arm_common_survivor N M hN hshort hM

theorem finite_orchard_subnetwork_cover (N : Network) (hN : LevelOne N) :
    FiniteCover N false ↔ ShortArms N :=
  Proof.finite_orchard_subnetwork_cover N hN

theorem finite_tcs_subnetwork_cover (N : Network) (hN : LevelOne N) :
    FiniteCover N true ↔ N.reticulations = ∅ ∨ RootTriangleOnly N :=
  Proof.finite_tcs_subnetwork_cover N hN

theorem tcs_subnetwork_obstruction (N : Network) (hN : LevelOne N)
    (hretic : N.reticulations ≠ ∅) (hbad : ¬RootTriangleOnly N) :
    ∃ M : Network, Subnetwork N M ∧ M.leaves.card = 2 ∧
      ∀ S : List Pair, MinimalReduction N S → TreeChildSequence S → ¬Reduced N M S false :=
  Proof.tcs_subnetwork_obstruction N hN hretic hbad

theorem equal_finite_subnetwork_optima (N : Network) (hN : LevelOne N)
    (hgood : N.reticulations = ∅ ∨ RootTriangleOnly N) :
    ∃ k : ℕ, Optimal N false false k ∧ Optimal N false true k :=
  Proof.equal_finite_subnetwork_optima N hN hgood

theorem survival_fork_triangle (P : Shape) (hids : P.vertices.Nodup)
    (hP : P.OnlyTriangles) : Optimal P.graph true false P.weight :=
  Proof.survival_fork_triangle P hids hP

theorem exact_subnetwork_cover_value (P : Shape) (hids : P.vertices.Nodup)
    (hP : P.ValueDomain) : Optimal P.graph false false P.subnetworkValue :=
  Proof.exact_subnetwork_cover_value P hids hP

end ReticulateTargets
