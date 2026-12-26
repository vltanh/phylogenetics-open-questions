module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace CoverTransfer

variable {V : Type} [DecidableEq V]

def Covers (edges : Finset (V × V)) (selected : Finset V) : Prop :=
  ∀ e ∈ edges, e.1 ∈ selected ∨ e.2 ∈ selected

def missed (edges : Finset (V × V)) (selected : Finset V) : Finset (V × V) :=
  edges.filter (fun e => e.1 ∉ selected ∧ e.2 ∉ selected)

def recover (edges : Finset (V × V)) (selected : Finset V) : Finset V :=
  selected ∪ (missed edges selected).image Prod.fst

end CoverTransfer
