module

public import Mathlib.Tactic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import FixingExtremum.Defs

@[expose] public section

namespace FixingExtremum

variable {α : Type*} [DecidableEq α]

def profile (U A : Finset α) (D : Finset (Finset α)) (x : α) : Finset (Finset α) :=
  (U \ A).powerset.filter (fun t => insert x t ∈ D)

end FixingExtremum
