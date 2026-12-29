module

public import Mathlib

@[expose] public section

namespace SoftwiredCounting

open Relation

def sole {V : Type} (R : V → V → Prop) (x y : V) : Prop :=
  R x y ∧ ∀ z, R z y → z = x

structure WitnessNet (V X : Type) where
  link : V → V → Prop
  root : V
  leaf : X → V
  time : V → ℕ
  later : ∀ u v, link u v → time u < time v
  noRoot : ∀ u, ¬ link u root
  parent : ∀ v, v ≠ root → ∃ u, link u v
  witness : V → X
  forced : ∀ u, ReflTransGen (sole link) u (leaf (witness u))

variable {V X : Type} (N : WitnessNet V X)

def Chooses (f : V → V) : Prop :=
  f N.root = N.root ∧ ∀ v, v ≠ N.root → N.link (f v) v

def kept (f : V → V) (u v : V) : Prop :=
  v ≠ N.root ∧ f v = u

def cladeOf (f : V → V) (v : V) : Set X :=
  {i | ReflTransGen (kept N f) v (N.leaf i)}

def familyOf (f : V → V) : Set (Set X) := Set.range (cladeOf N f)

def markedVertex (v : V) (C : Set X) (u : V) : Prop :=
  ReflTransGen N.link v u ∧ N.witness u ∈ C

def Accepts (v : V) (C : Set X) : Prop :=
  markedVertex N v C v ∧
  (∀ i, markedVertex N v C (N.leaf i) ↔ i ∈ C) ∧
  (∀ u, u ≠ N.root → u ≠ v →
    ∃ p, N.link p u ∧ (markedVertex N v C u ↔ markedVertex N v C p))

def Incomparable : Prop :=
  ∀ v p q, N.link p v → N.link q v → p ≠ q → ¬ ReflTransGen N.link p q

end SoftwiredCounting
