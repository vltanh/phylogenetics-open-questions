import Mathlib

/-! Definitions for the three-taxon K2P likelihood certificate.  This file contains
no problem-specific theorems and is shared by the paper, library, and challenge. -/

noncomputable section
namespace ThreeTaxonNewton
open Set

/-- DNA states in the order A, G, C, T. -/
abbrev DNA := Fin 4

/-- K2P with transition/transversion ratio 3, in x = exp(-t/2) coordinates. -/
def transition (x : ℝ) (i j : DNA) : ℝ :=
  if i = j then (1 + x + 2*x^2)/4
  else if i.val / 2 = j.val / 2 then (1 + x - 2*x^2)/4
  else (1-x)/4

/-- Probability of a site on a three-leaf star, summed over its uniform root. -/
def siteProbability (x y z : ℝ) (a b c : DNA) : ℝ :=
  (1/4 : ℝ) * ∑ h : DNA, transition x h a * transition y h b * transition z h c

/-- The actual thirteen-column alignment: nine AAC, two AGG, two ACT. -/
def likelihood (x : ℝ) : ℝ :=
  siteProbability x (1/6) (1/6) 0 0 2 ^ 9 *
  siteProbability x (1/6) (1/6) 0 1 1 ^ 2 *
  siteProbability x (1/6) (1/6) 0 2 3 ^ 2

def q₁ (x : ℝ) : ℝ := x^2 + 21
def q₂ (x : ℝ) : ℝ := 667 + 217*x - 84*x^2
def q₃ (x : ℝ) : ℝ := 133 - 43*x

def scaledLikelihood (x : ℝ) : ℝ := q₁ x ^ 9 * q₂ x ^ 2 * q₃ x ^ 2

def likelihoodScale : ℝ := (5/6912 : ℝ)^9 * (1/41472 : ℝ)^2 * (5/41472 : ℝ)^2

/-- The quartic that determines the sign of the likelihood derivative. -/
def numerator (x : ℝ) : ℝ :=
  43344*x^4 - 225533*x^3 + 229356*x^2 - 62727*x + 3780

def numeratorSlope (x : ℝ) : ℝ :=
  173376*x^3 - 676599*x^2 + 458712*x - 62727

def denominator (x : ℝ) : ℝ := q₁ x * q₂ x * q₃ x

def denominatorSlope (x : ℝ) : ℝ :=
  (2*x*q₂ x + q₁ x*(217-168*x))*q₃ x + q₁ x*q₂ x*(-43)

/-- The derivative of the actual log likelihood, proved in Main.lean. -/
def score (x : ℝ) : ℝ := 2*numerator x / denominator x

def scoreSlope (x : ℝ) : ℝ :=
  ((2*numeratorSlope x)*denominator x -
    (2*numerator x)*denominatorSlope x) / denominator x ^ 2

def newtonStep (x : ℝ) : ℝ := x - score x / deriv score x

/-- A strict maximum throughout a nondegenerate closed neighbourhood. -/
def StrictPeak (f : ℝ → ℝ) (a b r : ℝ) : Prop :=
  r ∈ Ioo a b ∧ ∀ x ∈ Icc a b, x ≠ r → f x < f r

/-- A rational upper bound for the likelihood throughout the first root bracket. -/
def firstPeakUpper : ℝ := q₁ (21/250)^9 * q₂ (21/250)^2 * q₃ (83/1000)^2

/-- The four simultaneous K2P state translations (the Klein four group). -/
def translate (k a : DNA) : DNA :=
  (![![0,1,2,3], ![1,0,3,2], ![2,3,0,1], ![3,2,1,0]] : DNA → DNA → DNA) k a

def patternBase (p t : Fin 3) : DNA :=
  (![![0,0,2], ![0,1,1], ![0,2,3]] : Fin 3 → Fin 3 → DNA) p t

def multiplicity (p : Fin 3) : ℕ := (![9,2,2] : Fin 3 → ℕ) p

/-- Base counts in the 52-column alignment containing all four translations. -/
def balancedBaseCount (t : Fin 3) (a : DNA) : ℕ :=
  ∑ p : Fin 3, multiplicity p *
    ∑ k : DNA, if translate k (patternBase p t) = a then 1 else 0

def balancedLikelihood (x : ℝ) : ℝ := ∏ k : DNA,
  siteProbability x (1/6) (1/6) (translate k 0) (translate k 0) (translate k 2) ^ 9 *
  siteProbability x (1/6) (1/6) (translate k 0) (translate k 1) (translate k 1) ^ 2 *
  siteProbability x (1/6) (1/6) (translate k 0) (translate k 2) (translate k 3) ^ 2

/-- Ordinary branch length and its K2P Fourier coordinate. -/
def fourier (t : ℝ) : ℝ := Real.exp (-t/2)
def branchLikelihood (t : ℝ) : ℝ := likelihood (fourier t)
def branchScore (t : ℝ) : ℝ := -(fourier t/2)*score (fourier t)
def branchNewtonStep (t : ℝ) : ℝ := t - branchScore t / deriv branchScore t

end ThreeTaxonNewton
