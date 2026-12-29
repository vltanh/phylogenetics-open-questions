module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace NeymanSiteClasses

open scoped BigOperators

abbrev Pattern := Fin 5

/-- The equality classes are all equal, first pair, outer pair,
last pair and all distinct, in that order. -/
def pattern {A : Type} [DecidableEq A] (x : A × A × A) : Pattern :=
  if x.1 = x.2.1 then
    if x.1 = x.2.2 then 0 else 1
  else if x.1 = x.2.2 then 2
  else if x.2.1 = x.2.2 then 3 else 4

def cellMass {A : Type} [Fintype A] [DecidableEq A]
    (labelMass : A × A × A → ℝ) (h : Pattern) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => pattern x = h), labelMass x

def counts {n : ℕ} (sample : Fin n → Pattern) (h : Pattern) : ℕ :=
  (Finset.univ.filter (fun i => sample i = h)).card

def countFiber (n : ℕ) (v : Pattern → ℕ) : Finset (Fin n → Pattern) :=
  Finset.univ.filter (fun sample => counts sample = v)

def countMass (n : ℕ) (p : Pattern → ℝ) (v : Pattern → ℕ) : ℝ :=
  (countFiber n v).card * ∏ h, p h ^ v h

end NeymanSiteClasses
