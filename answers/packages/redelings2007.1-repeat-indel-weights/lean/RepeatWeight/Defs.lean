import Mathlib

open scoped BigOperators

namespace RepeatWeight

noncomputable section

def PositiveLaw {X : Type*} [Fintype X] (pi : X → ℝ) : Prop :=
  (∀ x, 0 < pi x) ∧ (∑ x, pi x) = 1

def transition {X : Type*} [DecidableEq X] (pi : X → ℝ) (u : ℝ) (h x : X) : ℝ :=
  (if h = x then u else 0) + (1 - u) * pi x

inductive Split
  | ab_cd
  | ac_bd
  | ad_bc
  deriving DecidableEq, Fintype

def Split.cherries : Split → (Fin 4 × Fin 4) × (Fin 4 × Fin 4)
  | .ab_cd => ((0, 1), (2, 3))
  | .ac_bd => ((0, 2), (1, 3))
  | .ad_bc => ((0, 3), (1, 2))

def PatternMatches {X : Type*} (s : Split) (x : Fin 4 → X) : Prop :=
  let (a, b) := s.cherries
  x a.1 = x a.2 ∧ x b.1 = x b.2 ∧ x a.1 ≠ x b.1

def patternProbability {X : Type*} [Fintype X] [DecidableEq X]
    (pi : X → ℝ) (u v : ℝ) (s : Split) (x : Fin 4 → X) : ℝ :=
  let (a, b) := s.cherries
  ∑ i, ∑ j, pi i * transition pi v i j *
    (transition pi u i (x a.1) * transition pi u i (x a.2)) *
    (transition pi u j (x b.1) * transition pi u j (x b.2))

def wrongProbability (p q u v : ℝ) : ℝ :=
  let r := p * q
  let s := p + q
  r * (1 - u)^2 * (r * (1 + u)^2 + v * u^2 * (s - 4 * r))

def matchedExcess (p q u v : ℝ) : ℝ :=
  let s := p + q
  (1 - v) * p * q * u^2 * (s + (1 - s) * u^2)

def binaryPi (p : ℝ) (x : Bool) : ℝ :=
  if x then 1 - p else p

def binaryRatio (p u v : ℝ) : ℝ :=
  1 + matchedExcess p (1 - p) u v / wrongProbability p (1 - p) u v

def binaryWeight (p u v : ℝ) : ℝ :=
  Real.log (binaryRatio p u v)

def timeWeight (p a b lam : ℝ) : ℝ :=
  binaryWeight p (Real.exp (-lam * a)) (Real.exp (-lam * b))

def thresholdPolynomial (z : ℝ) : ℝ :=
  z^4 + 3 * z^2 + 7 * z - 3

def thresholdValue (z : ℝ) : ℝ :=
  (1 - 2 * z) / (4 * (1 - 2 * z) + 1 + 1 / z^2 + 2 / z^3)

def binaryTV (p u v : ℝ) (s t : Split) : ℝ :=
  (∑ x : Fin 4 → Bool,
    |patternProbability (binaryPi p) u v s x - patternProbability (binaryPi p) u v t x|) / 2

def optimalTVRate (a b : ℝ) : ℝ :=
  Real.log (1 + b / (2 * a)) / b

end

end RepeatWeight
