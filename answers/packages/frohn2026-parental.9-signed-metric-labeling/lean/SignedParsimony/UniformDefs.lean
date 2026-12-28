module

public import SignedParsimony.ProgramDefs

set_option autoImplicit false

@[expose] public section

namespace SignedParsimony

open Finset Relation
open scoped Classical

abbrev Color := Fin 3
abbrev Slot := Atom ⊕ Atom
abbrev Paths := Bool → Bool → Color

/-- Unit distance on three colors. -/
def gap (a b : Color) : ℕ := if a = b then 0 else 1

def paint (b : Bool) : Color := if b then 1 else 0

def bit (a : Color) : Bool := decide (a = 1)

def corridor (a b i j : Color) : ℕ :=
  gap a i + gap i j + gap j b +
    (if i = 0 then 4 else 0) + (if j = 1 then 4 else 0)

/-- Oppositely oriented paths have disjoint internal vertices. -/
def repel (a b : Color) (w : Paths) : ℕ :=
  corridor a b (w false false) (w false true) +
  corridor b a (w true false) (w true true) +
  (if a = 2 then 4 else 0) + (if b = 2 then 4 else 0)

structure Coloring where
  atom : Atom → Color
  slack : Row → Atom → Color
  paths : Row → Slot → Slot → Bool → Paths

def Coloring.value (z : Coloring) (a : Atom) : Color := if a = .one then 1 else z.atom a

def Coloring.read (z : Coloring) : Bits := fun a => bit (z.value a)

def Row.slots (r : Row) : Finset Slot := r.lhs.disjSum r.rhs

def Row.left (r : Row) (z : Coloring) : Slot → Color
  | .inl a => z.value a
  | .inr a => if r.le then z.slack r a else 0

def Row.right (_r : Row) (z : Coloring) : Slot → Color
  | .inl _ => 0
  | .inr a => z.value a

def localCost (a b c d : Color) (p q : Paths) : ℕ :=
  2 * gap a d + repel a c p + repel b d q

def Row.cost (r : Row) (z : Coloring) : ℕ :=
  ∑ i ∈ r.slots, ∑ j ∈ r.slots,
    localCost (r.left z i) (r.right z i) (r.left z j) (r.right z j)
      (z.paths r i j false) (z.paths r i j true)

def Row.base (r : Row) : ℕ := 8 * r.slots.card ^ 2

def metricCost (R : Finset Row) (F : Finset Atom) (z : Coloring) : ℕ :=
  mass z.read F + (F.card + 1) * ∑ r ∈ R, r.cost z

def baseline (R : Finset Row) (F : Finset Atom) : ℕ :=
  (F.card + 1) * ∑ r ∈ R, r.base

def uniformCost (N : Network) (S : Finset ℕ) (label : Character) : Coloring → ℕ :=
  metricCost (rows N S label) (fees N S)

def shift (N : Network) (S : Finset ℕ) (label : Character) : ℕ :=
  baseline (rows N S label) (fees N S)

def decode (S : Finset ℕ) (z : Coloring) : Lineage := readLineage S z.read

/-- Read membership bits within the fee budget. Above it use a constant
internal state and the observed singleton at each leaf. -/
def safeDecode (N : Network) (S : Finset ℕ) (label : Character) (a : ℕ)
    (z : Coloring) : Lineage :=
  if uniformCost N S label z ≤ shift N S label + (fees N S).card then decode S z
  else fun v => {if v ∈ N.leaves then label v else a}

end SignedParsimony
