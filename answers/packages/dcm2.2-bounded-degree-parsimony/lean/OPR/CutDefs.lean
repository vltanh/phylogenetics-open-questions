module

public import OPR.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Nodup

@[expose] public section

namespace OPR

variable {α : Type}

/-- An edge whose endpoints occur with the same literal sign. -/
structure Edge (α : Type) where
  u : α
  v : α
  sign : Bool

/-- A cut pays a unit reward for every bichromatic edge. -/
def cutSize (edges : List (Edge α)) (a : α → Bool) : Nat :=
  (edges.filter (fun e => a e.u != a e.v)).length

variable [DecidableEq α]

def support (e : Edge α) : Finset α := {e.u, e.v}

def atSign (v : α) (b : Bool) (e : Edge α) : Bool :=
  decide (v ∈ support e ∧ e.sign = b)

/-- The sign classes are spanning unions of vertex-disjoint cycles. -/
structure SignedGraph (vars : List α) (edges : List (Edge α)) : Prop where
  size : 5 ≤ vars.length
  vertices : vars.Nodup
  valid : ∀ e ∈ edges, e.u ∈ vars ∧ e.v ∈ vars ∧ e.u ≠ e.v
  simple : (edges.map support).Nodup
  degree : ∀ v ∈ vars, ∀ b, (edges.filter (atSign v b)).length = 2

def edgeClause (e : Edge α) : Clause α :=
  fun v => if v ∈ support e then some e.sign else none

def cutClauses (edges : List (Edge α)) : List (Clause α) := edges.map edgeClause

def sequenceOf (edges : List (Edge α)) (t : Taxon α) : List Bool :=
  edges.map fun e => character (edgeClause e) t

def errors (edges : List (Edge α)) (t : Taxon α) : Nat :=
  (edges.filter fun e => difference (edgeClause e) t).length

end OPR
