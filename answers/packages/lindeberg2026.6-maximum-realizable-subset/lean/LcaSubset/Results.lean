module
public import LcaSubset.Defs
public section
namespace LcaSubset

theorem split_criterion {V : Type} [Fintype V] [DecidableEq V]
    (arcs : Finset (V × V)) (simple : ∀ e ∈ arcs, e.1 ≠ e.2)
    (s : Table (Taxon V)) (sub : s ⊆ encode arcs) :
    feasible s ↔ acyclic (splitEdges s) := by
  sorry

theorem witness_order {V : Type} [Fintype V] [DecidableEq V]
    (arcs : Finset (V × V)) (simple : ∀ e ∈ arcs, e.1 ≠ e.2)
    (s : Table (Taxon V)) (sub : s ⊆ encode arcs) (ok : acyclic (splitEdges s)) :
    ∃ o : Taxon V ≃ Fin (Fintype.card (Taxon V)), ∀ e ∈ s, orderFits o e := by
  sorry

theorem feedback_threshold {V : Type} [Fintype V] [DecidableEq V]
    (arcs : Finset (V × V)) (simple : ∀ e ∈ arcs, e.1 ≠ e.2) (t : Nat) :
    (∃ s : Table (Taxon V), s ⊆ encode arcs ∧ feasible s ∧ (encode arcs).card ≤ s.card + t) ↔
      ∃ f : Finset V, feedback arcs f ∧ f.card ≤ t := by
  sorry

theorem cover_transfer {V : Type} [Fintype V] [DecidableEq V]
    (edges : Finset (V × V)) (simple : ∀ e ∈ edges, e.1 ≠ e.2)
    (s : Table (Taxon V)) (sub : s ⊆ encode (bidirect edges)) (ok : feasible s) :
    ∃ c : Finset V, cover edges c ∧ c.card + s.card ≤ (encode (bidirect edges)).card := by
  sorry

theorem weighted_caterpillar {X : Type} [Fintype X] [Nonempty X]
    (r : Table X) (hr : valid r) (w : Obs X → Nat) :
    ∃ o : X ≃ Fin (Fintype.card X), feasible (picked o r) ∧
      weight w (eligible r) ≤ 3 * weight w (picked o r) := by
  sorry

end LcaSubset
