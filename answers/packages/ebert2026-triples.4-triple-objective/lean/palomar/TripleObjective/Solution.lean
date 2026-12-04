import TripleObjective.Defs

set_option autoImplicit false

open scoped BigOperators

namespace TripleObjectiveChallenge

open TripleObjective

/-- Well-defined LCAs induce a closed cluster model and preserve display. -/
theorem network_to_cluster (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    (G : Network X) (valid : G.valid) :
    ∃ C : ClusterModel X, C.valid ∧ C.active = G.uniquePairs ∧
      (∀ p ∈ C.active, ∀ v, G.uniqueAt p v →
        ∀ x, x ∈ C.descendants p ↔ G.below (G.leaf x) v) ∧
      ∀ a t, G.displays a t ↔ C.displays a t := by
  sorry

/-- Closed clusters give a polynomial-size network with exactly the active LCAs. -/
theorem cluster_to_network (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    (C : ClusterModel X) (valid : C.valid) :
    ∃ G : Network X, G.valid ∧ G.uniquePairs = C.active ∧
      G.vertices ≤ Fintype.card X + C.active.card + 2 * (leafPairs X \ C.active).card + 1 ∧
      ∀ a t, G.displays a t ↔ C.displays a t := by
  sorry

/-- Ordinary common-close-leaf comparisons are exactly acyclic relations. -/
theorem rooted_anchor (X : Type) [Fintype X] [DecidableEq X] (x : X)
    (A : {v : X // v ≠ x} → {v : X // v ≠ x} → Prop) :
    Acyclic A ↔ ∃ G : Network X, G.valid ∧
      ∀ i j, DisplayRelation G false x i j ↔ A i j := by
  sorry

/-- Fixed-anchor comparisons are exactly strict partial orders. -/
theorem anchored_anchor (X : Type) [Fintype X] [DecidableEq X] (x : X)
    (A : {v : X // v ≠ x} → {v : X // v ≠ x} → Prop) :
    (Irreflexive A ∧ Transitive A) ↔ ∃ G : Network X, G.valid ∧
      ∀ i j, DisplayRelation G true x i j ↔ A i j := by
  sorry

/-- Preservation of the required-only score in the hardness reduction. -/
theorem score_reduction (X : Type) [Fintype X] [DecidableEq X] (x : X)
    (arcs : Finset ({v : X // v ≠ x} × {v : X // v ≠ x}))
    (loopless : ∀ e ∈ arcs, e.1 ≠ e.2) (anchored : Bool) (k : ℕ) :
    (∃ G : Network X, G.valid ∧ k ≤ score G anchored (RootedRequests x arcs)) ↔
    (∃ B ⊆ arcs, k ≤ B.card ∧ Acyclic (fun i j => (i,j) ∈ B)) := by
  sorry

/-- An exact optimum at a Pareto point's forbidden count recovers the point. -/
theorem cap_finds_pareto (S : Finset (ℕ × ℕ)) (p q : ℕ × ℕ)
    (pareto : Nondominated S p) (hq : q ∈ S) (cap : q.2 ≤ p.2)
    (maximal : ∀ r ∈ S, r.2 ≤ p.2 → r.1 ≤ q.1) :
    q = p := by
  sorry

end TripleObjectiveChallenge
