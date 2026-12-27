module

public import SignedParsimony.Defs

set_option autoImplicit false

@[expose] public section

namespace SignedParsimony

open Finset Relation
open scoped Classical

/-- The set-valued PPS program permits empty internal sets. -/
def sourceLineage (N : Network) (S : Finset ℕ) (label : Character) (A : Lineage) : Prop :=
  (A N.root).card = 1 ∧
  (∀ v ∈ N.nodes, A v ⊆ S) ∧
  (∀ v ∈ N.leaves, A v = {label v}) ∧
  (∀ v ∈ N.nodes.erase N.root, (A v).card ≤ ∑ u ∈ N.parents v, (A u).card)

inductive Atom
  | member (v s : ℕ)
  | change (v s : ℕ)
  | one
  deriving DecidableEq

structure Row where
  lhs : Finset Atom
  rhs : Finset Atom
  le : Bool
  deriving DecidableEq

abbrev Bits := Atom → Bool

def mass (x : Bits) (B : Finset Atom) : ℕ := ∑ a ∈ B, bitVal (x a)

def Row.OK (r : Row) (x : Bits) : Prop :=
  if r.le then mass x r.lhs ≤ mass x r.rhs else mass x r.lhs = mass x r.rhs

def satisfies (R : Finset Row) (x : Bits) : Prop := x .one = true ∧ ∀ r ∈ R, r.OK x

def markers (S : Finset ℕ) (v : ℕ) : Finset Atom := S.image (.member v)

def capacities (N : Network) (S : Finset ℕ) (v : ℕ) : Finset Atom :=
  ((N.parents v) ×ˢ S).image fun p => .member p.1 p.2

def history (N : Network) (v s : ℕ) : Finset Atom :=
  (N.parents v).image fun u => .member u s

def introRow (N : Network) (v s : ℕ) : Row :=
  ⟨{.member v s},insert (.change v s) (history N v s),true⟩

def rows (N : Network) (S : Finset ℕ) (label : Character) : Finset Row :=
  {⟨markers S N.root,{.one},false⟩} ∪
  ((N.nodes.erase N.root).image fun v => ⟨markers S v, capacities N S v,true⟩) ∪
  (N.leaves.image fun v => ⟨markers S v,{.one},false⟩) ∪
  (N.leaves.image fun v => ⟨{.member v (label v)},{.one},false⟩) ∪
  (((N.nodes.erase N.root) ×ˢ S).image fun p => introRow N p.1 p.2)

def fees (N : Network) (S : Finset ℕ) : Finset Atom :=
  ((N.nodes.erase N.root) ×ˢ S).image fun p => .change p.1 p.2

def readLineage (S : Finset ℕ) (x : Bits) : Lineage :=
  fun v => S.filter fun s => x (.member v s) = true

def encode (N : Network) (A : Lineage) : Bits
  | .one => true
  | .member v s => decide (s ∈ A v)
  | .change v s => decide (s ∈ A v \ incoming N A v)

end SignedParsimony
