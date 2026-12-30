module
public import DenseEnumeration.Defs
import all DenseEnumeration.Defs
public section

namespace DenseEnumeration
open Finset Relation Relation.ReflTransGen


/-- Sums are disjoint alternatives. Products choose both children independently.
An atom records the reticulation cost of a fixed local choice. -/
inductive Plan
  | empty
  | atom (cost : Nat)
  | either (left right : Plan)
  | both (left right : Plan)

@[expose] def Ways : Plan → Type
  | .empty => Empty
  | .atom _ => Unit
  | .either p q => Ways p ⊕ Ways q
  | .both p q => Ways p × Ways q

def weight : (p : Plan) → Ways p → Nat
  | .empty, i => Empty.elim i
  | .atom n, _ => n
  | .either p q, i => Sum.elim (weight p) (weight q) i
  | .both p q, i => weight p i.1 + weight q i.2

def mass : Plan → Nat
  | .empty => 0
  | .atom _ => 1
  | .either p q => mass p + mass q
  | .both p q => mass q * mass p

def coeff : Plan → Nat → Nat
  | .empty, _ => 0
  | .atom n, d => if n = d then 1 else 0
  | .either p q, d => coeff p d + coeff q d
  | .both p q, d => ∑ i : Fin (d+1), coeff q (d-i.val) * coeff p i.val

def Models (X : Taxa) (spec : Network → Prop) (p : Plan) (assemble : Ways p → Network) : Prop :=
  (∀ w, spec (assemble w)) ∧
  (∀ i j, Iso X (assemble i) (assemble j) → i = j) ∧
  (∀ N, spec N → ∃ i, Iso X N (assemble i))

def hybridCount (N : Network) := (retics N N.vertices).card

end DenseEnumeration
