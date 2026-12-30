module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.FinRange

@[expose] public section

noncomputable section

namespace OrderedDisplays

/-- At a fork, p is the left stationary mass and rho is the other eigenvalue. -/
inductive Hierarchy (L : Type) where
  | leaf (label : L) : Hierarchy L
  | fork (p rho : ℝ) (left right : Hierarchy L) : Hierarchy L

variable {L : Type}

def labels : Hierarchy L → List L
  | .leaf i => [i]
  | .fork _ _ left right => labels left ++ labels right

def depth : Hierarchy L → ℕ
  | .leaf _ => 0
  | .fork _ _ left right => 1 + max (depth left) (depth right)

def Switch (p r : ℝ) : Prop :=
  0 < p ∧ p < 1 ∧ 0 < |r| ∧ |r| < 1 ∧ 0 ≤ p + (1-p)*r ∧ 0 ≤ (1-p) + p*r

def Parameters : Hierarchy L → Prop
  | .leaf _ => True
  | .fork p rho left right =>
    0 < p ∧ p < 1 ∧ 0 < |rho| ∧ |rho| < 1 ∧
      0 ≤ p + (1-p)*rho ∧ 0 ≤ (1-p) + p*rho ∧
      Parameters left ∧ Parameters right

def Valid (t : Hierarchy L) : Prop := (labels t).Nodup ∧ Parameters t

def leftMass (p : ℝ) (s : Bool) : ℝ := if s then 1-p else p

def switchJoint (p rho : ℝ) (k : ℕ) (s t : Bool) : ℝ :=
  leftMass p s * (leftMass p t + rho^k * ((if s = t then 1 else 0) - leftMass p t))

def marginal [DecidableEq L] (i : L) : Hierarchy L → ℝ
  | .leaf j => if i = j then 1 else 0
  | .fork p _ left right => p * marginal i left + (1-p) * marginal i right

/-- The pair law of independent stationary switches, grouped by the two first branches. -/
def joint [DecidableEq L] (k : ℕ) (i j : L) : Hierarchy L → ℝ
  | .leaf x => if (i = x ∧ j = x) then 1 else 0
  | .fork p rho left right =>
    switchJoint p rho k false false * joint k i j left +
    switchJoint p rho k true true * joint k i j right +
    switchJoint p rho k false true * marginal i left * marginal j right +
    switchJoint p rho k true false * marginal i right * marginal j left

def normalizedCross [DecidableEq L] (t : Hierarchy L) (i j : L) (k : ℕ) : ℝ :=
  joint k i j t / (marginal i t * marginal j t)

/-- Eigenvalue at the divergence times the product on its strict ancestors. -/
def lcaBase [DecidableEq L] (i j : L) : Hierarchy L → Option ℝ
  | .leaf _ => none
  | .fork _ rho left right =>
    if i ∈ labels left ∧ j ∈ labels left then
      (lcaBase i j left).map (rho * ·)
    else if i ∈ labels right ∧ j ∈ labels right then
      (lcaBase i j right).map (rho * ·)
    else if (i ∈ labels left ∧ j ∈ labels right) ∨ (i ∈ labels right ∧ j ∈ labels left) then
      some rho
    else none

/-- Equality as leaf-labelled parameterized trees, allowing joint state/child swaps. -/
inductive Same : Hierarchy L → Hierarchy L → Prop where
  | leaf (i : L) : Same (.leaf i) (.leaf i)
  | keep (p rho : ℝ) {a b c d : Hierarchy L} :
      Same a c → Same b d → Same (.fork p rho a b) (.fork p rho c d)
  | swap (p rho : ℝ) {a b c d : Hierarchy L} :
      Same a d → Same b c → Same (.fork p rho a b) (.fork (1-p) rho c d)

def covariance [DecidableEq L] (t : Hierarchy L) (i : L) (k : ℕ) : ℝ :=
  joint k i i t - (marginal i t)^2

def lagDet [DecidableEq L] (t : Hierarchy L) (i : L) : ℝ :=
  covariance t i 0 * covariance t i 2 - (covariance t i 1)^2

def figS10First (p q rho sigma : ℝ) : Hierarchy (Fin 3) :=
  .fork p rho (.leaf 0) (.fork q sigma (.leaf 2) (.leaf 1))

def figS10Second (p q rho sigma : ℝ) : Hierarchy (Fin 3) :=
  .fork p rho (.fork q sigma (.leaf 0) (.leaf 2)) (.leaf 1)

/-- Both diagonal entries of the one-step switch transition are positive. -/
def PositiveHold : Hierarchy L → Prop
  | .leaf _ => True
  | .fork p r a b =>
    0 < p + (1-p)*r ∧ 0 < (1-p)+p*r ∧ PositiveHold a ∧ PositiveHold b

end OrderedDisplays
