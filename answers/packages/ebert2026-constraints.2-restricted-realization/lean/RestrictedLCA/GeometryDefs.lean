module

public import RestrictedLCA.Defs

@[expose] public noncomputable section

open scoped Classical

namespace RestrictedLCA

/-- A pair has a least common ancestor among the allowed nodes. -/
def JoinAt {V : Type} [PartialOrder V] (C : Set V) (x y u : V) : Prop :=
  u ∈ C ∧ x ≤ u ∧ y ≤ u ∧ ∀ w ∈ C, x ≤ w → y ≤ w → u ≤ w

def Side {V : Type} [PartialOrder V] (A B : V) (x : V) (a : Bool) : Prop :=
  if a then x ≤ B ∧ ¬x ≤ A else x ≤ A ∧ ¬x ≤ B

def Fork {V : Type} [PartialOrder V] (C : Set V) (U A B : V) : Prop :=
  A ∈ C ∧ B ∈ C ∧ A < U ∧ B < U ∧
  ∀ x y v, Side A B x false → Side A B y true → JoinAt C x y v → v = U

def BinaryAt {V : Type} [PartialOrder V] (U A B : V) : Prop :=
  A < U ∧ B < U ∧ ∀ v, v < U → v ≤ A ∨ v ≤ B

/-- The child leading to a tree path has the current vertex as sole parent. -/
def TreePaths (V : Type) [PartialOrder V] : Prop :=
  ∀ v : V, ¬IsMin v → ∃ t : V, t < v ∧ ∀ z, t < z → v ≤ z

def TwoCover {V : Type} [PartialOrder V] (C : Set V) (U A B : V) : Prop :=
  A ∈ C ∧ B ∈ C ∧ A < U ∧ B < U ∧ ∀ v ∈ C, v < U → v ≤ A ∨ v ≤ B

def Private {X : Type} (C : Set (Set X)) : Prop :=
  ∀ A ∈ C, ∃ x ∈ A, ∀ B ∈ C, x ∈ B → A ⊆ B ∨ B ⊆ A

def Touch {X : Type} (A B : Set X) : Prop :=
  (A ∩ B).Nonempty ∧ ¬A ⊆ B ∧ ¬B ⊆ A

def LevelLaw {X : Type} (C : Set (Set X)) : Prop :=
  ∀ A ∈ C, ∀ B ∈ C, ∀ D ∈ C, Touch A B → Touch A D → A ∩ B = A ∩ D

def GallLaw {X : Type} (C : Set (Set X)) : Prop :=
  ∀ A ∈ C, ∀ B ∈ C, ∀ D ∈ C, Touch A B → Touch A D → ¬Touch B D

def ClusterJoin {X : Type} (C : Set (Set X)) (x y : X) (U : Set X) : Prop :=
  JoinAt C {x} {y} U

def Intersections {X : Type} (C : Set (Set X)) : Set (Set X) :=
  C ∪ {K | ∃ A ∈ C, ∃ B ∈ C, Touch A B ∧ K = A ∩ B}

end RestrictedLCA
