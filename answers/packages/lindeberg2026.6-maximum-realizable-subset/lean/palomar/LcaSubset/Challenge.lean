module

public import LcaSubset.Defs

public section

namespace LcaSubsetChallenge

open LcaSubset

theorem split_criterion {V : Type} [Fintype V] [DecidableEq V]
    (arcs : Finset (V × V)) (s : Table (Taxon V)) (sub : s ⊆ encode arcs) :
    feasible s ↔ acyclic (splitEdges s) := by
  sorry

theorem feedback_threshold {V : Type} [Fintype V] [DecidableEq V]
    (arcs : Finset (V × V)) (t : ℕ) :
    (∃ s : Table (Taxon V), s ⊆ encode arcs ∧ feasible s ∧ (encode arcs).card ≤ s.card + t) ↔
      ∃ f : Finset V, feedback arcs f ∧ f.card ≤ t := by
  sorry

theorem cover_budget_iff {V : Type} [Fintype V] [DecidableEq V] (edges : Finset (V × V)) (t : ℕ) :
    (∃ s : Table (Taxon V), s ⊆ encode (bidirect edges) ∧ feasible s ∧
      (encode (bidirect edges)).card ≤ s.card + t) ↔
      ∃ c : Finset V, cover edges c ∧ c.card ≤ t := by
  sorry

theorem cover_transfer {V : Type} [Fintype V] [DecidableEq V] (edges : Finset (V × V))
    (s : Table (Taxon V)) (sub : s ⊆ encode (bidirect edges)) (ok : feasible s) :
    ∃ c : Finset V, cover edges c ∧ c.card + s.card ≤ (encode (bidirect edges)).card := by
  sorry

theorem order_event_fraction {X : Type} [DecidableEq X] (p q : Pair X)
    (leftSize : p.card ≤ 2) (rightSize : q.card = 2) (distinct : p ≠ q) :
    (p ∪ q).card ≤ 3 * (q \ p).card := by
  sorry

end LcaSubsetChallenge
