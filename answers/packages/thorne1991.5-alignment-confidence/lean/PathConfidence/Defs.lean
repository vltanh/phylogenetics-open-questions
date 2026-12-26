module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
public import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Multiset.Count
public import Mathlib.Tactic.Linarith

@[expose] public section

open scoped BigOperators

namespace PathConfidence

def pathWeight {E : Type} (w : E → ℝ) (edges : List E) : ℝ :=
  (edges.map w).prod

def fiber {P G : Type} [DecidableEq G] (U : Finset P) (group : P → G) (g : G) : Finset P :=
  U.filter (fun p => group p = g)

noncomputable def quota (coverage : ℝ) (n : ℕ) : ℕ :=
  ⌈coverage * (n : ℝ)⌉₊

end PathConfidence
