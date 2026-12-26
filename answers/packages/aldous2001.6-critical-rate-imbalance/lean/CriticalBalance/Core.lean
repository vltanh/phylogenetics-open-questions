import Mathlib

namespace CriticalBalance

noncomputable section

open scoped BigOperators

/-- The process starts from one A. Each parent persists after a birth. -/
inductive SpeciesType where
  | A | B
  deriving DecidableEq

def birthRate («λ₀» μ : ℝ) : SpeciesType → SpeciesType → ℝ
  | .A, .B => «λ₀»
  | .B, .B => μ
  | _, .A => 0

def deathRate («λ₀» μ : ℝ) : SpeciesType → ℝ
  | .A => «λ₀»
  | .B => μ

def weight (ρ : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => weight ρ k * (ρ + (k : ℝ)) / ((k : ℝ) + 1)

def orientations (n : ℕ) : Finset ℕ := Finset.Icc 1 (n - 1)

def weightSum (ρ : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ orientations n, weight ρ (i - 1)

def splitMass (ρ : ℝ) (n i : ℕ) : ℝ :=
  weight ρ (i - 1) / weightSum ρ n

def tailMass (ρ : ℝ) (n m : ℕ) : ℝ :=
  ∑ i ∈ orientations n, if m ≤ min i (n - i) then splitMass ρ n i else 0

def survivorProbability (μ t : ℝ) : ℝ := 1 / (1 + μ * t)

def q (μ t : ℝ) : ℝ := 1 - survivorProbability μ t

def cloneMass (μ r : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then q μ r else survivorProbability μ r ^ 2 * q μ r ^ (j - 1)

def immigrantMass (ρ μ r : ℝ) (k : ℕ) : ℝ :=
  Real.rpow (survivorProbability μ r) ρ * weight ρ k * q μ r ^ k

def noOlderClone (ρ μ t r : ℝ) : ℝ :=
  Real.rpow ((1 + μ * r) / (1 + μ * t)) ρ

/-- Density conditional on A surviving, indexed by its and the oldest clone's sizes. -/
def oldestDensity («λ₀» μ t r : ℝ) (i j : ℕ) : ℝ :=
  «λ₀» * noOlderClone («λ₀» / μ) μ t r * cloneMass μ r j *
    immigrantMass («λ₀» / μ) μ r (i - 1)

def rootWeight («λ₀» μ t : ℝ) (n i : ℕ) : ℝ :=
  ∫ r in (0 : ℝ)..t, oldestDensity «λ₀» μ t r i (n - i)

inductive Shape where
  | leaf
  | fork (left right : Shape)
  deriving DecidableEq

def Shape.size : Shape → ℕ
  | .leaf => 1
  | .fork l r => l.size + r.size

/-- Mass after choosing left-right orders at random. -/
def yuleShapeMass : Shape → ℝ
  | .leaf => 1
  | .fork l r =>
      splitMass 1 (l.size + r.size) l.size * yuleShapeMass l * yuleShapeMass r

def founderShapeMass (ρ : ℝ) : Shape → ℝ
  | .leaf => 1
  | .fork l r =>
      (splitMass ρ (l.size + r.size) l.size * founderShapeMass ρ l * yuleShapeMass r +
        splitMass ρ (l.size + r.size) r.size * yuleShapeMass l * founderShapeMass ρ r) / 2

def harmonic (m : ℕ) : ℝ :=
  ∑ h ∈ Finset.Icc 1 m, (1 : ℝ) / (h : ℝ)

def yuleMean (n : ℕ) : ℝ := (n : ℝ) * harmonic (n / 2) - 2 * ((n / 2 : ℕ) : ℝ)

def rootColless (n i : ℕ) : ℝ := |2 * (i : ℝ) - (n : ℝ)|

/-- Recurrence from the founder and homogeneous subtree laws. -/
def CollessRecurrence (ρ : ℝ) (mean : ℕ → ℝ) : Prop :=
  mean 1 = 0 ∧
    ∀ n, 2 ≤ n →
      mean n = ∑ i ∈ orientations n,
        splitMass ρ n i * (rootColless n i + mean i + yuleMean (n - i))

def direction (ρ : ℝ) : ℝ := (ρ - 1) * (ρ - 2)

def mixedValue (loss first second : ℝ) : ℝ := (1 - loss) * first + loss * second

end

end CriticalBalance
