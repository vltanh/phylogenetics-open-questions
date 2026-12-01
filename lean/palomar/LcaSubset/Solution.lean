module
public import LcaSubset.Results
public section

namespace LcaSubsetChallenge
open LcaSubset

theorem split_criterion {V : Type} [Fintype V] [DecidableEq V]
    (arcs : Finset (V × V)) (simple : ∀ e ∈ arcs, e.1 ≠ e.2)
    (s : Table (Taxon V)) (sub : s ⊆ encode arcs) :
    feasible s ↔ acyclic (splitEdges s) :=
  LcaSubset.split_criterion arcs simple s sub

theorem witness_order {V : Type} [Fintype V] [DecidableEq V]
    (arcs : Finset (V × V)) (simple : ∀ e ∈ arcs, e.1 ≠ e.2)
    (s : Table (Taxon V)) (sub : s ⊆ encode arcs) (ok : acyclic (splitEdges s)) :
    ∃ o : Taxon V ≃ Fin (Fintype.card (Taxon V)), ∀ e ∈ s, orderFits o e :=
  LcaSubset.witness_order arcs simple s sub ok

theorem feedback_threshold {V : Type} [Fintype V] [DecidableEq V]
    (arcs : Finset (V × V)) (simple : ∀ e ∈ arcs, e.1 ≠ e.2) (t : Nat) :
    (∃ s : Table (Taxon V), s ⊆ encode arcs ∧ feasible s ∧ (encode arcs).card ≤ s.card + t) ↔
      ∃ f : Finset V, feedback arcs f ∧ f.card ≤ t :=
  LcaSubset.feedback_threshold arcs simple t

theorem cover_transfer {V : Type} [Fintype V] [DecidableEq V]
    (edges : Finset (V × V)) (simple : ∀ e ∈ edges, e.1 ≠ e.2)
    (s : Table (Taxon V)) (sub : s ⊆ encode (bidirect edges)) (ok : feasible s) :
    ∃ c : Finset V, cover edges c ∧ c.card + s.card ≤ (encode (bidirect edges)).card :=
  LcaSubset.cover_transfer edges simple s sub ok

theorem weighted_caterpillar {X : Type} [Fintype X] [Nonempty X]
    (r : Table X) (hr : valid r) (w : Obs X → Nat) :
    ∃ o : X ≃ Fin (Fintype.card X), feasible (picked o r) ∧
      weight w (eligible r) ≤ 3 * weight w (picked o r) :=
  LcaSubset.weighted_caterpillar r hr w

end LcaSubsetChallenge
