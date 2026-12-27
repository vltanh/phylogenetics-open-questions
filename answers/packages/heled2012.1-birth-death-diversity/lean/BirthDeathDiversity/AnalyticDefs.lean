module

public import BirthDeathDiversity.RankDefs
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

noncomputable section

namespace BirthDeathDiversity

open MeasureTheory Set
open scoped BigOperators

/-- Gernhard's transformed age law for a merger with `k` entering lineages.
The oldest of the `n` order statistics is the stem origin, not a speciation event. -/
def rankAgeMeasure (n k : ℕ) : Measure ℝ :=
  ProbabilityTheory.betaMeasure ((n - k : ℕ) + 1) k

/-- Inverse of the complete-sampling node-age CDF, for birth > death. -/
def supercriticalQuantile (birth death u : ℝ) : ℝ :=
  Real.log ((birth - death * u) / (birth * (1 - u))) / (birth - death)

/-- Critical birth=death inverse CDF. -/
def criticalQuantile (birth u : ℝ) : ℝ := u / (birth * (1 - u))

/-- The explicit Gernhard representation, including critical rates.
Only `0 < u < 1` carries probability in `rankAgeMeasure`. -/
def birthDeathQuantile (birth death u : ℝ) : ℝ :=
  if death = birth then criticalQuantile birth u
  else supercriticalQuantile birth death u

/-- Complete-sampling supercritical node-age CDF. -/
def supercriticalCDF (birth death t : ℝ) : ℝ :=
  birth * (1 - Real.exp (-(birth - death) * t)) /
    (birth - death * Real.exp (-(birth - death) * t))

/-- Complete-sampling critical node-age CDF. -/
def criticalCDF (birth t : ℝ) : ℝ := birth * t / (1 + birth * t)

/-- Two-lineage coalescent waiting density, using Heled's mean-`N` convention. -/
def waitingDensity (N t : ℝ) : ℝ := (1 / N) * Real.exp (-(1 / N) * t)

/-- Jukes--Cantor dissimilarity, with `s = 8 * mutationRate / 3`. -/
def jcDissimilarity (s t : ℝ) : ℝ := (3 / 4 : ℝ) * (1 - Real.exp (-s * t))

/-- The conditional MSC expectation at a fixed species divergence time. -/
def conditionalDissimilarity (N s divergence : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), waitingDensity N t * jcDissimilarity s (divergence + t)

/-- Average sequence dissimilarity in the published ranked-age representation.
This is a finite mixture of genuine beta probability measures and an exponential
coalescent waiting integral; it is not defined by the formula to be proved. -/
def birthDeathASD (n : ℕ) (birth death N s : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 n, pairRankWeight n k *
    ∫ u, conditionalDissimilarity N s (birthDeathQuantile birth death u)
      ∂rankAgeMeasure n k

/-- Species-pair divergence Laplace transform in the same ranked-age law. -/
def pairLaplace (n : ℕ) (birth death s : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 n, pairRankWeight n k *
    ∫ u, Real.exp (-s * birthDeathQuantile birth death u) ∂rankAgeMeasure n k

/-- A positive Euler integral, with ordinary natural powers in its beta density.
For `m >= 0`, `k >= 1`, `a >= 0`, and `0 <= q < 1`, this is the unnormalised
hypergeometric term used in the closed formula. -/
def eulerIntegral (m k : ℕ) (a q : ℝ) : ℝ :=
  ∫ u in Ioo (0 : ℝ) 1,
    u ^ m * (1 - u) ^ (k - 1) * (((1 - u) / (1 - q * u)) ^ a : ℝ)

/-- Critical counterpart of the Euler integral. -/
def criticalIntegral (m k : ℕ) (birth s : ℝ) : ℝ :=
  ∫ u in Ioo (0 : ℝ) 1,
    u ^ m * (1 - u) ^ (k - 1) * Real.exp (-s * criticalQuantile birth u)

/-- Explicit finite positive-integral formula for a supercritical pair transform. -/
def supercriticalFormula (n : ℕ) (birth death s : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 n,
    pairRankWeight n k /
      ProbabilityTheory.beta ((n - k : ℕ) + 1) k *
    eulerIntegral (n - k) k (s / (birth - death)) (death / birth)

/-- Exact critical transform, valid at birth = death > 0. -/
def criticalFormula (n : ℕ) (birth s : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 n,
    pairRankWeight n k /
      ProbabilityTheory.beta ((n - k : ℕ) + 1) k *
    criticalIntegral (n - k) k birth s

end BirthDeathDiversity
