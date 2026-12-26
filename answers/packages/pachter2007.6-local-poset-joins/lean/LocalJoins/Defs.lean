module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace LocalJoins

abbrev Arc (V : Type*) := V → V → Prop
abbrev Columns (V R : Type*) := V → R → ℕ → Prop

def StrictReach {V : Type*} (old : Arc V) : Arc V := Relation.TransGen old

def Reach {V : Type*} (old : Arc V) : Arc V := Relation.ReflTransGen old

def WeakReach {V : Type*} (old : Arc V) : Arc V :=
  Reach (fun a b => old a b ∨ old b a)

def Acyclic {V : Type*} (old : Arc V) : Prop :=
  ∀ v, ¬ StrictReach old v v

def Ordered {V R : Type*} (cols : Columns V R) (old : Arc V) : Prop :=
  ∀ a b r i j, StrictReach old a b → cols a r i → cols b r j → i < j

def CrossOK {V R : Type*} (cols : Columns V R) (old : Arc V) (tail head : V) : Prop :=
  ∀ a b r i j, Reach old a tail → Reach old head b → cols a r i → cols b r j → i < j

def addArc {V : Type*} (old : Arc V) (tail head : V) : Arc V :=
  fun a b => old a b ∨ (a = tail ∧ b = head)

def extend {V : Type*} (old : Arc V) (S : Set (V × V)) : Arc V :=
  fun a b => old a b ∨ (a, b) ∈ S

def collapse {V : Type*} [DecidableEq V] (u v x : V) : V :=
  if x = v then u else x

def collapsedArc {V : Type*} [DecidableEq V] (old : Arc V) (u v : V) : Arc V :=
  fun a b => ∃ x y, old x y ∧ collapse u v x = a ∧ collapse u v y = b

def collapsedCols {V R : Type*} [DecidableEq V]
    (cols : Columns V R) (u v : V) : Columns V R :=
  fun a r i => ∃ x, collapse u v x = a ∧ cols x r i

def Route {V : Type*} (old : Arc V) : List (V × V) → V → V → Prop
  | [], a, b => Reach old a b
  | e :: rest, a, b => Reach old a e.1 ∧ Route old rest e.2 b

def BadPath {V R : Type*} (cols : Columns V R) (old : Arc V) (route : List (V × V)) : Prop :=
  ∃ a b r i j, Route old route a b ∧ cols a r i ∧ cols b r j ∧ j ≤ i

def ForestConnectors {V K : Type*} (comp : V → K) (S : Set (V × V)) : Prop :=
  ∀ e ∈ S, ¬ WeakReach
    (fun a b => ∃ f ∈ S, f ≠ e ∧ comp f.1 = a ∧ comp f.2 = b)
    (comp e.1) (comp e.2)

end LocalJoins
