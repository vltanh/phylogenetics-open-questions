import Mathlib

/-! Definitions shared verbatim with the independent Palomar challenge.
    Source-reviewed draft: this project has not been compiled. -/

namespace RateCurvature

noncomputable section

def gammaDistance (β : ℝ) (L : ℝ → ℝ) (t : ℝ) : ℝ :=
  β * (Real.exp (-(Real.log (L t)) / β) - 1)

def gammaSlope (β : ℝ) (L M₁ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(Real.log (L t)) / β) * M₁ t / L t

def gammaCurvature (β : ℝ) (L M₁ M₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(Real.log (L t)) / β) / (β * (L t) ^ 2) *
    ((β + 1) * (M₁ t) ^ 2 - β * L t * M₂ t)

def slowMass (p a t : ℝ) : ℝ := p * Real.exp (-a * t)
def fastMass (p b t : ℝ) : ℝ := (1 - p) * Real.exp (-b * t)

def twoLaplace (p a b t : ℝ) : ℝ := slowMass p a t + fastMass p b t
def twoMoment₁ (p a b t : ℝ) : ℝ := a * slowMass p a t + b * fastMass p b t
def twoMoment₂ (p a b t : ℝ) : ℝ := a ^ 2 * slowMass p a t + b ^ 2 * fastMass p b t

def curvaturePolynomial (a b β z : ℝ) : ℝ :=
  a ^ 2 + (2 * a * b - β * (b - a) ^ 2) * z + b ^ 2 * z ^ 2

def rootCenter (a b β : ℝ) : ℝ := β * (b - a) ^ 2 - 2 * a * b
def discriminant (a b β : ℝ) : ℝ := (rootCenter a b β) ^ 2 - 4 * a ^ 2 * b ^ 2
def lowerRoot (a b β : ℝ) : ℝ :=
  (rootCenter a b β - Real.sqrt (discriminant a b β)) / (2 * b ^ 2)
def upperRoot (a b β : ℝ) : ℝ :=
  (rootCenter a b β + Real.sqrt (discriminant a b β)) / (2 * b ^ 2)

def odds (z₀ δ t : ℝ) : ℝ := z₀ * Real.exp (-δ * t)
def crossingTime (z₀ δ z : ℝ) : ℝ := Real.log (z₀ / z) / δ
def tailTime (a δ D : ℝ) : ℝ := max 0 (Real.log (D / a ^ 2) / δ)

def weightedMean {ι : Type*} [Fintype ι] (w r : ι → ℝ) : ℝ := ∑ i, w i * r i
def weightedSecond {ι : Type*} [Fintype ι] (w r : ι → ℝ) : ℝ := ∑ i, w i * r i ^ 2

def finiteMoment {ι : Type*} [Fintype ι] (w r : ι → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∑ i, (w i * Real.exp (-r i * t)) * r i ^ k

def tiltedWeight {ι : Type*} [Fintype ι] (w r : ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  (w i * Real.exp (-r i * t)) / finiteMoment w r 0 t

def latticeRate {ι : Type*} (a δ : ℝ) (k : ι → ℕ) (i : ι) : ℝ :=
  a + δ * (k i : ℝ)

def latticeCoordinate (δ t : ℝ) : ℝ := Real.exp (-δ * t)
def latticeTime (δ x : ℝ) : ℝ := -Real.log x / δ

def latticeMomentPolynomial {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (a δ : ℝ) (k : ι → ℕ) (j : ℕ) : Polynomial ℝ :=
  ∑ i, Polynomial.monomial (k i) (w i * latticeRate a δ k i ^ j)

def latticeCurvaturePolynomial {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (a δ β : ℝ) (k : ι → ℕ) : Polynomial ℝ :=
  Polynomial.C (β + 1) * latticeMomentPolynomial w a δ k 1 ^ 2 -
    Polynomial.C β * latticeMomentPolynomial w a δ k 0 *
      latticeMomentPolynomial w a δ k 2

end
end RateCurvature
