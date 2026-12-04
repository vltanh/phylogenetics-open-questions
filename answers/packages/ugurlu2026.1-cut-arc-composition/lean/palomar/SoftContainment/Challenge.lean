import SoftContainment.Model

namespace SoftContainmentDraft

theorem cut_arc_head_unique {V : Type*} (n : Network V)
    (hReach : n.rootReachable) (hDag : n.acyclic) {u v : V}
    (hCut : n.cutArc u v) :
    ∀ a, n.arc a v → a = u := by
  sorry

theorem cut_arc_is_selected {V : Type*} (n : Network V)
    (hReach : n.rootReachable) (hDag : n.acyclic) {u v : V}
    (hCut : n.cutArc u v) (f : V → V) :
    n.selected f u v := by
  sorry

theorem unique_projection_location {P X : Type*} (s : Skeleton P X)
    (hTree : s.isTree) {p q : P} {c : Set X}
    (hp : s.atPiece p c) (hq : s.atPiece q c) :
    p = q := by
  sorry

theorem crossing_precludes_membership {P X : Type*} (s : Skeleton P X)
    (hTree : s.isTree) (family : P → LocalClusters P X)
    (hLocal : ∀ p, s.localFamily p (family p)) {c : Set X}
    (hCrosses : s.rejected c) :
    c ∉ s.graftedClusters family := by
  sorry

theorem proper_cluster_projection {P X : Type*} (s : Skeleton P X)
    (hTree : s.isTree) (family : P → LocalClusters P X)
    (hLocal : ∀ p, s.localFamily p (family p)) {p : P} {c : Set X}
    (hPlace : s.atPiece p c) (hProper : c ≠ s.zone (.inl p))
    (hFullPorts : s.expansion (s.projection p c) = c) :
    c ∈ s.graftedClusters family ↔ s.projection p c ∈ family p := by
  sorry

theorem cut_arc_reduction {P X : Type*} (s : Skeleton P X)
    (hTree : s.isTree) (options : P → Set (LocalClusters P X))
    (hLocal : ∀ p family, family ∈ options p → s.localFamily p family)
    (target : Set (Set X)) (hTarget : ∀ c ∈ target, c.Nonempty) :
    (∃ family : P → LocalClusters P X,
        (∀ p, family p ∈ options p) ∧ target ⊆ s.graftedClusters family) ↔
      (∀ c ∈ target, ¬ s.rejected c) ∧
      (∀ p, ∃ family ∈ options p, s.requirements target p ⊆ family) := by
  sorry

end SoftContainmentDraft
