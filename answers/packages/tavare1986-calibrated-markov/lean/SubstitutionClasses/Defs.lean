module

public import Mathlib

@[expose] public section

namespace SubstitutionClasses

/-- The indices stand for A, C, G and T in that order. -/
abbrev Base := Fin 4

inductive Change
  | same
  | transition
  | transversion
  deriving DecidableEq

def classify (i j : Base) : Change :=
  if i = j then .same
  else if i.val % 2 = j.val % 2 then .transition else .transversion

def classMass (w : Base → Base → ℝ) (c : Change) : ℝ :=
  ∑ i, ∑ j, if classify i j = c then w i j else 0

def offDiagonal (w : Base → Base → ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else w i j

def scaled (a : ℝ) (w : Base → Base → ℝ) : Base → Base → ℝ := fun i j => a * w i j

noncomputable def amongChanges (w : Base → Base → ℝ) (c : Change) : ℝ :=
  classMass w c / offDiagonal w

/-- The instantaneous, directed flux under the stationary law π. -/
def flux (π : Base → ℝ) (Q : Base → Base → ℝ) : Base → Base → ℝ := fun i j => π i * Q i j

def detailedBalance (π : Base → ℝ) (P : Base → Base → ℝ) : Prop :=
  ∀ i j, π i * P i j = π j * P j i

/-- Two conditionally independent paths with the same finite-time kernel. -/
def pairTable (π : Base → ℝ) (P : Base → Base → ℝ) : Base → Base → ℝ :=
  fun i j => ∑ x, π x * P x i * P x j

def twoSteps (P : Base → Base → ℝ) : Base → Base → ℝ := fun i j => ∑ x, P i x * P x j

def pathArgument (duration : ℝ) (Q : Base → Base → ℝ) : Base → Base → ℝ :=
  scaled duration Q

noncomputable def uniform (_ : Base) : ℝ := 1 / 4

def kimuraRates (a b : ℝ) (i j : Base) : ℝ :=
  match classify i j with
  | .same => -(a + 2 * b)
  | .transition => a
  | .transversion => b

/-- Kimura's two-rate kernel in terms of its two nontrivial spectral values. -/
noncomputable def kimuraKernel (u v : ℝ) (i j : Base) : ℝ :=
  match classify i j with
  | .same => 1 / 4 + u / 4 + v / 2
  | .transition => 1 / 4 + u / 4 - v / 2
  | .transversion => (1 - u) / 4

end SubstitutionClasses
