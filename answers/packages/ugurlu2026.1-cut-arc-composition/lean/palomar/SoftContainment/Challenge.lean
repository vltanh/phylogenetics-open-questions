module

public import SoftContainment.Model

public section

namespace SoftContainment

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

theorem distinct_ports_disjoint {P X : Type*} (s : Skeleton P X)
    (tree : s.isTree) {p : P} {a b : Junction P X} (ha : a ∈ s.ports p)
    (hb : b ∈ s.ports p) (hne : a ≠ b) : Disjoint (s.zone a) (s.zone b) := by
  sorry

theorem unique_projection_location {P X : Type*} (s : Skeleton P X)
    (tree : s.isTree) {p q : P} {c : Set X}
    (hp : s.atPiece p c) (hq : s.atPiece q c) : p = q := by
  sorry

theorem expansion_projects {P X : Type*} (s : Skeleton P X) (tree : s.isTree)
    (p : P) (a : Set (Junction P X)) (ports : a ⊆ s.ports p) :
    s.projection p (s.expansion a) = a := by
  sorry

theorem projection_expands {P X : Type*} (s : Skeleton P X)
    (p : P) (c : Set X) (within : c ⊆ s.zone (.inl p))
    (full : ∀ v ∈ s.projection p c, s.zone v ⊆ c) :
    s.expansion (s.projection p c) = c := by
  sorry

theorem crossing_precludes_membership {P X : Type*} (s : Skeleton P X)
    (tree : s.isTree) (family : P → LocalClusters P X)
    (localFamily : ∀ p, s.localFamily p (family p)) {c : Set X}
    (crosses : s.rejected c) :
    c ∉ s.graftedClusters family := by
  sorry

theorem proper_cluster_projection {P X : Type*} (s : Skeleton P X)
    (tree : s.isTree) (family : P → LocalClusters P X)
    (localFamily : ∀ p, s.localFamily p (family p)) {p : P} {c : Set X}
    (place : s.atPiece p c) (proper : c ≠ s.zone (.inl p))
    (expanded : s.expansion (s.projection p c) = c) :
    c ∈ s.graftedClusters family ↔ s.projection p c ∈ family p := by
  sorry

theorem cut_arc_reduction {P X : Type*} (s : Skeleton P X)
    (tree : s.isTree) (options : P → Set (LocalClusters P X))
    (localFamily : ∀ p family, family ∈ options p → s.localFamily p family)
    (target : Set (Set X)) (nonempty : ∀ c ∈ target, c.Nonempty) :
    (∃ family : P → LocalClusters P X,
        (∀ p, family p ∈ options p) ∧ target ⊆ s.graftedClusters family) ↔
      (∀ c ∈ target, ¬ s.rejected c) ∧
      (∀ p, ∃ family ∈ options p, s.requirements target p ⊆ family) := by
  sorry

end SoftContainment
