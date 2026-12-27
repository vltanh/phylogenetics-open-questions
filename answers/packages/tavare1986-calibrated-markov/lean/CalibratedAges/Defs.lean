module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace CalibratedAges

noncomputable section

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The ordered joint table for two branches with the same finite-time kernel. -/
def pairJoint (π : n → ℝ) (P : Matrix n n ℝ) : Matrix n n ℝ :=
  P.transpose * Matrix.diagonal π * P

def stationaryKernel (π : n → ℝ) (P : Matrix n n ℝ) : Prop :=
  (∀ i, ∑ j, P i j = 1) ∧ (∀ j, ∑ i, π i * P i j = π j)

def rowMass (J : Matrix n n ℝ) (i : n) : ℝ := ∑ j, J i j

def colMass (J : Matrix n n ℝ) (j : n) : ℝ := ∑ i, J i j

/-- The paralinear formula with the conventional nucleotide divisor. -/
def pairDistance (J : Matrix n n ℝ) : ℝ :=
  -Real.log J.det / 4 + ((∑ i, Real.log (rowMass J i)) + ∑ j, Real.log (colMass J j)) / 8

def substitutionKernel (Q : Matrix n n ℝ) (age : ℝ) : Matrix n n ℝ :=
  NormedSpace.exp (age • Q)

def clockDistance (π : n → ℝ) (Q : Matrix n n ℝ) (age : ℝ) : ℝ :=
  pairDistance (pairJoint π (substitutionKernel Q age))

def meanDistance {P : Type} (pairs : Finset P) (D : P → ℝ) : ℝ :=
  (∑ p ∈ pairs, D p) / pairs.card

def datedAge (referenceAge distance referenceDistance : ℝ) : ℝ :=
  referenceAge * (distance / referenceDistance)

end

end CalibratedAges
