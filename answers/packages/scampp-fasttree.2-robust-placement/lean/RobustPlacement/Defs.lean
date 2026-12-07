module

public import Mathlib

public noncomputable section

namespace RobustPlacement

open scoped BigOperators

variable {X : Type*} [MetricSpace X]

/-- Path projection and midpoint identities in the geometric realization of a tree. -/
structure TreePaths (X : Type*) [MetricSpace X] where
  midpoint : X → X → X
  project : X → X → X → X
  projected_on_path : ∀ x a b, dist a (project x a b) + dist (project x a b) b = dist a b
  through_left : ∀ x a b, dist x a = dist x (project x a b) + dist (project x a b) a
  through_right : ∀ x a b, dist x b = dist x (project x a b) + dist (project x a b) b
  through_midpoint : ∀ x a b,
    dist x (midpoint a b) = dist x (project x a b) + dist (project x a b) (midpoint a b)
  midpoint_coordinate : ∀ x a b,
    dist (project x a b) (midpoint a b) = |dist a (project x a b) - dist a b / 2|

def DiameterPair (S : Set X) (a b : X) : Prop :=
  a ∈ S ∧ b ∈ S ∧ ∀ y ∈ S, ∀ z ∈ S, dist y z ≤ dist a b

abbrev Atoms (X : Type*) := List (X × ℝ)

def mass (atoms : Atoms X) : ℝ := (atoms.map Prod.snd).sum

def moment (atoms : Atoms X) (f : X → ℝ) : ℝ :=
  (atoms.map (fun item => item.2 * f item.1)).sum

def risk (atoms : Atoms X) (x : X) : ℝ := moment atoms (dist x)

def UnitOn (S : Set X) (p : Atoms X) : Prop :=
  mass p = 1 ∧ ∀ item ∈ p, item.1 ∈ S ∧ 0 ≤ item.2

def weightedMedian (atoms : Atoms X) (x : X) : Prop := ∀ y, risk atoms x ≤ risk atoms y

def risks (observed : Atoms X) (tail : ℝ) (support : Set X) (x : X) : Set ℝ :=
  {z | ∃ p, UnitOn support p ∧ z = risk observed x + tail * risk p x}

def upperRisk (observed : Atoms X) (tail : ℝ) (support : Set X) (x : X) : ℝ :=
  sSup (risks observed tail support x)

def threshold (q : ℝ) : ℝ := 1 - 1 / (2*q)

variable {m : ℕ}

def capFeasible (cap amount : Fin m → ℝ) (tail : ℝ) : Prop :=
  (∀ j, 0 ≤ amount j ∧ amount j ≤ cap j) ∧ ∑ j, amount j = tail

def fill : ℝ → List (ℝ × ℝ) → ℝ
  | _, [] => 0
  | left, row :: rest =>
    let amount := min left row.2
    amount * row.1 + fill (left - amount) rest

def cappedLosses (observed : Atoms X) (tail : ℝ) (cap : Fin m → ℝ)
    (S : Fin m → Set X) (x : X) : Set ℝ :=
  {v | ∃ amount : Fin m → ℝ, capFeasible cap amount tail ∧
    ∃ laws : Fin m → Atoms X, (∀ j, UnitOn (S j) (laws j)) ∧
    v = risk observed x + ∑ j, amount j * risk (laws j) x}

def cappedRisk (observed : Atoms X) (tail : ℝ) (cap : Fin m → ℝ)
    (S : Fin m → Set X) (x : X) : ℝ := sSup (cappedLosses observed tail cap S x)

end RobustPlacement
