module

public import Mathlib

@[expose] public section

namespace SoftContainment

structure Network (V : Type*) where
  root : V
  arc : V → V → Prop

def Network.reaches {V : Type*} (n : Network V) :=
  Relation.ReflTransGen n.arc

def Network.rootReachable {V : Type*} (n : Network V) : Prop :=
  ∀ v, n.reaches n.root v

def Network.acyclic {V : Type*} (n : Network V) : Prop :=
  ∀ v, ¬ Relation.TransGen n.arc v v

def Network.reticulation {V : Type*} (n : Network V) (v : V) : Prop :=
  ∃ a b, a ≠ b ∧ n.arc a v ∧ n.arc b v

def Network.avoidsEdge {V : Type*} (n : Network V) (u v a b : V) : Prop :=
  (n.arc a b ∨ n.arc b a) ∧ ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u))

def Network.cutArc {V : Type*} (n : Network V) (u v : V) : Prop :=
  n.arc u v ∧ ¬ Relation.ReflTransGen (n.avoidsEdge u v) u v

def Network.selected {V : Type*} (n : Network V) (f : V → V) (u v : V) : Prop :=
  n.arc u v ∧ (n.reticulation v → f v = u)

abbrev Junction (P X : Type*) := P ⊕ X
abbrev LocalClusters (P X : Type*) := Set (Set (Junction P X))

structure Skeleton (P X : Type*) where
  root : P
  arc : Junction P X → Junction P X → Prop

def Skeleton.reaches {P X : Type*} (s : Skeleton P X) :=
  Relation.ReflTransGen s.arc

def Skeleton.isTree {P X : Type*} (s : Skeleton P X) : Prop :=
  (∀ v, s.reaches (.inl s.root) v) ∧
  (∀ v, ¬ Relation.TransGen s.arc v v) ∧
  (∀ u v w, s.arc u w → s.arc v w → u = v) ∧
  (∀ x v, ¬ s.arc (.inr x) v) ∧
  (∀ u, ∃ x, s.reaches u (.inr x))

def Skeleton.zone {P X : Type*} (s : Skeleton P X) (node : Junction P X) : Set X :=
  {x | s.reaches node (.inr x)}

def Skeleton.ports {P X : Type*} (s : Skeleton P X) (p : P) : Set (Junction P X) :=
  {v | s.arc (.inl p) v}

def Skeleton.projection {P X : Type*} (s : Skeleton P X) (p : P) (c : Set X) :
    Set (Junction P X) :=
  {v | v ∈ s.ports p ∧ ¬ Disjoint (s.zone v) c}

def Skeleton.expansion {P X : Type*} (s : Skeleton P X) (a : Set (Junction P X)) :
    Set X :=
  {x | ∃ v ∈ a, x ∈ s.zone v}

def Skeleton.atPiece {P X : Type*} (s : Skeleton P X) (p : P) (c : Set X) : Prop :=
  c ⊆ s.zone (.inl p) ∧ ∃ a ∈ s.projection p c, ∃ b ∈ s.projection p c, a ≠ b

def Skeleton.rejected {P X : Type*} (s : Skeleton P X) (c : Set X) : Prop :=
  ∃ p, s.atPiece p c ∧ ∃ a ∈ s.projection p c, ¬ s.zone a ⊆ c

def Skeleton.requirements {P X : Type*} (s : Skeleton P X) (target : Set (Set X))
    (p : P) : LocalClusters P X :=
  {a | ∃ c ∈ target, s.atPiece p c ∧ c ≠ s.zone (.inl p) ∧ a = s.projection p c}

def Skeleton.laminar {Y : Type*} (clusters : Set (Set Y)) : Prop :=
  ∀ a ∈ clusters, ∀ b ∈ clusters, Disjoint a b ∨ a ⊆ b ∨ b ⊆ a

def Skeleton.localFamily {P X : Type*} (s : Skeleton P X) (p : P)
    (family : LocalClusters P X) : Prop :=
  s.ports p ∈ family ∧
  (∀ a ∈ s.ports p, ({a} : Set (Junction P X)) ∈ family) ∧
  (∀ a ∈ family, a.Nonempty ∧ a ⊆ s.ports p) ∧ Skeleton.laminar family

-- Expansion of local families after grafting and removal of duplicate clusters.
def Skeleton.graftedClusters {P X : Type*} (s : Skeleton P X)
    (family : P → LocalClusters P X) : Set (Set X) :=
  {c | (∃ v, c = s.zone v) ∨ ∃ p, ∃ a ∈ family p, c = s.expansion a}

end SoftContainment
