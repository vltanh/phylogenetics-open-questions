module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.Permutation
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace JointGallDraft

noncomputable def chainValue {X : Type*} [DecidableEq X] (factor : X → Finset X → ℝ) :
    List X → ℝ
  | [] => 1
  | x :: xs => factor x xs.toFinset * chainValue factor xs

def realizes {X : Type*} [DecidableEq X] (ports : Finset X) (order : List X) : Prop :=
  order.Nodup ∧ order.toFinset = ports

def optimal {X : Type*} [DecidableEq X] (factor : X → Finset X → ℝ)
    (ports : Finset X) (value : ℝ) : Prop :=
  (∃ order, realizes ports order ∧ chainValue factor order = value) ∧
  ∀ order, realizes ports order → chainValue factor order ≤ value

noncomputable def matchMass (isMatch : Bool) : ℝ := if isMatch then 1 else 0

noncomputable def treeProbability (isMatch : Bool) (tail : ℝ) : ℝ :=
  if isMatch then 1 - 2*tail/3 else tail/3

noncomputable def geneProbability (m₀ m₁ : Bool) (gamma tail₀ tail₁ : ℝ) : ℝ :=
  gamma * treeProbability m₀ tail₀ + (1-gamma)*treeProbability m₁ tail₁

noncomputable def saturatedProbability (m₀ m₁ : Bool) (gamma : ℝ) : ℝ :=
  gamma * matchMass m₀ + (1-gamma)*matchMass m₁

noncomputable def smooth (epsilon p : ℝ) : ℝ := epsilon/3 + (1-epsilon)*p

noncomputable def logScore {I : Type*} [Fintype I] (count : I → ℝ) (p : I → ℝ) : ℝ :=
  ∑ i, count i * Real.log (p i)

end JointGallDraft
