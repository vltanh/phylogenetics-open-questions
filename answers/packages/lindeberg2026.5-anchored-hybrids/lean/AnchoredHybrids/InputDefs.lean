module

public import AnchoredHybrids.Model

set_option autoImplicit false

@[expose] public section

namespace AnchoredHybridsDraft

open Finset Relation

variable {I X Y V : Type*}

def LabelLCA [DecidableEq V] (g : DAG V) (leaf : Y ↪ V) (p : Sym2 Y) (u : V) : Prop :=
  ∃ x y, p = s(x,y) ∧ IsLCA g (leaf x) (leaf y) u

def Realizes [DecidableEq V] (R : Sym2 Y → Sym2 Y → Prop) (g : DAG V) (leaf : Y ↪ V) : Prop :=
  (∀ v, Leaf g v ↔ ∃ x, leaf x = v) ∧
  ∀ p q, R p q → ∃ u v, LabelLCA g leaf p u ∧ LabelLCA g leaf q v ∧
    ((¬ TransGen R q p → Descends g v u ∧ u ≠ v) ∧ (TransGen R q p → u = v))

def Paired [DecidableEq V] (R S : Sym2 Y → Sym2 Y → Prop) (g : DAG V)
    (leaf : Y ↪ V) : Prop :=
  Realizes R g leaf ∧
    ∀ p q, S p q → ∃ u v, LabelLCA g leaf p u ∧ LabelLCA g leaf q v ∧
      ¬ Descends g u v ∧ ¬ Descends g v u

structure Prescription (I X : Type*) where
  yes : I → X → Prop
  no : I → X → Prop

def Completes (A : Prescription I X) (m : X → Finset I) : Prop :=
  ∀ i x, (A.yes i x → i ∈ m x) ∧ (A.no i x → i ∉ m x)

abbrev Key (I X : Type*) := Sym2 (LeafLabel I X)

def anchor (i : I) (b : Bool) : LeafLabel I X := .inr (i,b)

def rowKey (i : I) : Key I X := s(anchor i false,anchor i true)

inductive Demands (A : Prescription I X) : Key I X → Key I X → Prop
  | own (i : I) (b : Bool) : Demands A s(anchor i b,anchor i b) (rowKey i)
  | apart (i j : I) (b : Bool) (hn : i ≠ j) :
      Demands A (rowKey i) s(anchor i false,anchor j b)
  | yes (i : I) (x : X) (h : A.yes i x) : Demands A s(.inl x,.inl x) (rowKey i)
  | no (i : I) (x : X) (h : A.no i x) : Demands A (rowKey i) s(anchor i false,.inl x)

inductive ColorRow (X : Type*)
  | left
  | right
  | vertex (x : X)
  deriving DecidableEq, Fintype

instance : PartialOrder (ColorRow X) where
  le := Eq
  le_refl := fun _ => rfl
  le_trans := fun _ _ _ => Eq.trans
  le_antisymm := fun _ _ h _ => h

instance [DecidableEq X] : DecidableLE (ColorRow X) :=
  fun a b => (inferInstance : Decidable (a = b))

def colorSpec (E : X → X → Prop) : Prescription (ColorRow X) X where
  yes i x := match i with
    | .left | .right => True
    | .vertex y => x = y
  no i x := match i with
    | .left | .right => False
    | .vertex y => E x y

def Colorable (E : X → X → Prop) (k : ℕ) :=
  ∃ f : X → Fin k, ∀ x y, E x y → f x ≠ f y

def Budget (R S : Sym2 Y → Sym2 Y → Prop) (network perBlock : Bool) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (g : DAG (Fin n)) (leaf : Y ↪ Fin n),
    (network = true → Rooted g) ∧ Paired R S g leaf ∧
    (if perBlock then Level g else HybridCount g) ≤ k

end AnchoredHybridsDraft
