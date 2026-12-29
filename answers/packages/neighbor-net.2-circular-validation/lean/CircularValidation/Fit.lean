module

public import CircularValidation.Core

set_option autoImplicit false

@[expose] public section

namespace CircularValidation
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ} {d o f : Distance n} {p q u v : Chord n} {x y a b c e : Fin n}
  {ε η : ℝ} {t : Quartet n} {w z : Chord n → ℝ}


def squareLoss (g d : Distance n) :=
  ∑ p ∈ chords n, (g p.1 p.2 - d p.1 p.2)^2

def fitting (d g : Distance n) :=
  circular g ∧ ∀ v, circular v → squareLoss g d ≤ squareLoss v d

def dualFeasible (z : Distance n) :=
  ∀ p ∈ chords n, 0 ≤ ∑ x ∈ chords n, z x.1 x.2 * splitDistance p x.1 x.2

def dualGap (o g z : Distance n) :=
  ∑ p ∈ chords n, ((g p.1 p.2 - o p.1 p.2 - z p.1 p.2)^2 + 2 * z p.1 p.2 * g p.1 p.2)

def fitRadius (ε : ℝ) (o g z : Distance n) :=
  ε + Real.sqrt ((chords n).card * ε^2) / 2 + Real.sqrt (dualGap o g z)

end
end CircularValidation
