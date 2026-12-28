module

public import MinimumClosure.Proofs

public section

namespace MinimumClosureDraft

open Finset

theorem canonical_contains_input {Vertex : Type*} [DecidableEq Vertex]
    (edges : Vertex → Vertex → Prop) :
    Candidate edges (Canonical edges) := by
  exact Proofs.canonical_contains_input edges

theorem anchored_path_in_every_candidate {Vertex : Type*} [DecidableEq Vertex]
    (edges : Vertex → Vertex → Prop)
    (relation : Symbol Vertex → Symbol Vertex → Prop)
    (admissible : Candidate edges relation)
    (i j : Vertex) (defined : Incident edges i) (path : Reach edges i j) :
    relation (.anchored i) (.anchored j) := by
  exact Proofs.anchored_path_in_every_candidate edges relation admissible i j defined path

theorem common_anchor_full_closure {Vertex : Type*} [DecidableEq Vertex]
    (edges : Vertex → Vertex → Prop) (p q : Symbol Vertex) :
    Plus edges p q ↔ Canonical edges p q := by
  exact Proofs.common_anchor_full_closure edges p q

theorem reachability_preserves_pair_support {Vertex : Type*}
    (edges subsetEdges : Vertex → Vertex → Prop)
    (loopFree : ∀ v, ¬ edges v v) (sub : ∀ v w, subsetEdges v w → edges v w)
    (same : ∀ v w, Reach edges v w ↔ Reach subsetEdges v w)
    (v : Vertex) :
    Incident edges v ↔ Incident subsetEdges v := by
  exact Proofs.reachability_preserves_pair_support edges subsetEdges loopFree sub same v

theorem closure_preservation_iff_reachability {Vertex : Type*} [DecidableEq Vertex]
    (edges subsetEdges : Vertex → Vertex → Prop)
    (loopFree : ∀ v, ¬ edges v v) (sub : ∀ v w, subsetEdges v w → edges v w) :
    (∀ p q, Plus edges p q ↔ Plus subsetEdges p q) ↔
      ∀ v w, Reach edges v w ↔ Reach subsetEdges v w := by
  exact Proofs.closure_preservation_iff_reachability edges subsetEdges loopFree sub

theorem sccs_admit_binary_spine_ranks {Vertex : Type*} [Fintype Vertex]
    (edges : Vertex → Vertex → Prop) :
    ∃ depth : Vertex → ℕ,
      (∀ v w, Reach edges v w ∧ Reach edges w v → depth v = depth w) ∧
      ∀ v w, edges v w → ¬ Reach edges w v → depth v > depth w := by
  exact Proofs.sccs_admit_binary_spine_ranks edges

theorem strong_budget_equivalent_to_cycle {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (arcs : Finset (Vertex × Vertex)) (large : 2 ≤ Fintype.card Vertex) :
    (∃ chosen : Finset (Vertex × Vertex),
        chosen ⊆ arcs ∧ chosen.card ≤ Fintype.card Vertex ∧ Strong chosen) ↔
      Hamiltonian arcs := by
  exact Proofs.strong_budget_equivalent_to_cycle arcs large

theorem strong_component_path_cannot_leave {Vertex : Type*}
    (edges : Vertex → Vertex → Prop) (start visit finish : Vertex)
    (toward : Reach edges start visit) (after : Reach edges visit finish)
    (back : Reach edges finish start) :
    Reach edges start visit ∧ Reach edges visit start := by
  exact Proofs.strong_component_path_cannot_leave edges start visit finish toward after back

theorem quotient_cover_requires_arc {Component : Type*}
    (edges : Component → Component → Prop) (start finish : Component)
    (noCycle : ∀ a, ¬ Relation.TransGen edges a a)
    (reachable : Relation.TransGen edges start finish)
    (cover : ∀ mid, ¬ (Relation.TransGen edges start mid ∧
      Relation.TransGen edges mid finish)) :
    edges start finish := by
  exact Proofs.quotient_cover_requires_arc edges start finish noCycle reachable cover

end MinimumClosureDraft
