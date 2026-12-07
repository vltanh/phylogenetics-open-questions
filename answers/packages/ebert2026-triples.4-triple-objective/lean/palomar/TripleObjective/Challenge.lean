module

public import TripleObjective.Defs

public section

namespace TripleObjective

theorem network_to_cluster (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    (G : Network X) (valid : G.valid) : ∃ C : ClusterModel X, C.valid ∧
      C.active = G.uniquePairs ∧
      (∀ p ∈ C.active, ∀ v, G.uniqueAt p v →
        ∀ x, x ∈ C.descendants p ↔ G.below (G.leaf x) v) ∧
      ∀ a t, G.displays a t ↔ C.displays a t := by
  sorry

theorem display_acyclic {X : Type} [DecidableEq X] (G : Network X) (valid : G.valid)
    (a : Bool) (x : X) : Acyclic (DisplayRelation G a x) := by
  sorry

theorem anchor_order {X : Type} [DecidableEq X] (G : Network X) (valid : G.valid)
    (x : X) :
    (∀ i, ¬ DisplayRelation G true x i i) ∧
      ∀ i j k, DisplayRelation G true x i j →
        DisplayRelation G true x j k → DisplayRelation G true x i k := by
  sorry

theorem displayed_requests_subgraph {X : Type} [Fintype X] [DecidableEq X] (x : X)
    (arcs : Finset ({v : X // v ≠ x} × {v : X // v ≠ x}))
    (G : Network X) (valid : G.valid) (anchored : Bool) :
    ∃ B ⊆ arcs, B.card = score G anchored (RootedRequests x arcs) ∧
      Acyclic (fun i j => (i, j) ∈ B) := by
  sorry

theorem cap_finds_pareto (S : Finset (ℕ × ℕ)) (p q : ℕ × ℕ)
    (pareto : Nondominated S p) (hq : q ∈ S) (cap : q.2 ≤ p.2)
    (maximal : ∀ r ∈ S, r.2 ≤ p.2 → r.1 ≤ q.1) : q = p := by
  sorry

end TripleObjective
