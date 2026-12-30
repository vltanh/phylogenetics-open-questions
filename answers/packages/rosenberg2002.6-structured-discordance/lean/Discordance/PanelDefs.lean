module

public import Discordance.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset
open scoped Classical

namespace Discordance

variable {I J : Type*}

/-- A pattern is the set of opportunities without an exchange. -/
def patternMass [Fintype I] [DecidableEq I] (p : I → ℝ) (B : Finset I) : ℝ :=
  (∏ i ∈ B, p i) * ∏ i ∈ univ \ B, (1 - p i)

def expected [Fintype I] [DecidableEq I] (p : I → ℝ) (f : Finset I → ℝ) : ℝ :=
  ∑ B, patternMass p B * f B

def contrast [DecidableEq I] (f : Finset I → ℝ) (S : Finset I) : ℝ :=
  ∑ B ∈ S.powerset, (-1 : ℝ) ^ (S \ B).card * f B

def subsetSum (f : Finset I → ℝ) (B : Finset I) : ℝ := ∑ S ∈ B.powerset, f S

/-- Survival per unit of each exposure, under nonnegative integrated rates. -/
def survival (c : I → J → ℝ) (i : I) (j : J) : ℝ := Real.exp (-c i j)

def node (x : I → J → ℝ) (S : Finset I) (j : J) : ℝ := ∏ i ∈ S, x i j

def moment [Fintype J] (u : J → ℝ) (n : J → ℕ) : ℝ := ∏ j, u j ^ n j

def observation [Fintype I] [DecidableEq I] [Fintype J]
    (x : I → J → ℝ) (f : Finset I → ℝ) (n : J → ℕ) : ℝ :=
  expected (fun i => moment (x i) n) f

/-- Aggregate the coefficients of equal nodes before comparing models. -/
def spectrum [Fintype I] [DecidableEq I] (x : I → J → ℝ) (f : Finset I → ℝ)
    (u : J → ℝ) : ℝ :=
  ∑ S, if node x S = u then contrast f S else 0

/-- Total degree with an integer exposure in each direction. -/
def degreeOf [Fintype J] (n : J → ℕ) : ℕ := ∑ j, n j

/-- Distinct product nodes, including the empty product. -/
def nodes [Fintype I] (x : I → J → ℝ) : Finset (J → ℝ) := univ.image (node x)

end Discordance
