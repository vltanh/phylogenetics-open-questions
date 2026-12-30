module

public import TripletMax.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

namespace TripletMax

abbrev Clade := Finset ℕ
abbrev Price := Clade → ℕ
abbrev Family := List Tree

/-- A candidate has distinct leaf labels and the prescribed taxon union. -/
def On (X : Clade) (t : Tree) : Prop := WellFormed t ∧ leaves t = X

def clusters : Tree → Finset Clade
  | .leaf a => {{a}}
  | .fork l r => insert (leaves l ∪ leaves r) (clusters l ∪ clusters r)

def shared (A B : Finset Clade) : ℕ := (A ∩ B).card

def fullRF (t g : Tree) : ℕ :=
  ((clusters t \ clusters g) ∪ (clusters g \ clusters t)).card

def sumRF (t : Tree) (P : Family) : ℕ := (P.map (fullRF t)).sum

def support (P : Family) : Finset Clade :=
  (P.map clusters).foldr (· ∪ ·) ∅

def freq (P : Family) (A : Clade) : ℕ :=
  (P.map fun g => if A ∈ clusters g then 1 else 0).sum

/-- The internal-cluster price includes the root and excludes the leaves. -/
def price (w : Price) : Tree → ℕ
  | .leaf _ => 0
  | .fork l r => price w l + price w r + w (leaves l ∪ leaves r)

def spine : Tree → List ℕ → Tree
  | t, [] => t
  | t, x :: xs => .fork (spine t xs) (.leaf x)

def depth (t : Tree) (A : Clade) : ℕ := (lca t A).length

end TripletMax
