module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section
/-! Inheritance laws and the routing model at one pulse. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace InheritanceMoments

/-- An arbitrary probability distribution of locus-specific inheritance probabilities. -/
abbrev Law := ProbabilityMeasure unitInterval

def moment (μ : Law) (k : ℕ) : ℝ :=
  ∫ p : unitInterval, (p : ℝ) ^ k ∂(μ : Measure unitInterval)

def mixedMoment (μ : Law) (a b : ℕ) : ℝ :=
  ∫ p : unitInterval, (p : ℝ) ^ a * (1 - (p : ℝ)) ^ b ∂(μ : Measure unitInterval)

def SameMoments (μ ν : Law) (n : ℕ) : Prop :=
  ∀ k, k ≤ n → moment μ k = moment ν k

/-- Conditional binomial routing of n ancestral lineages at one hybrid node. -/
def countProbability (n k : ℕ) (p : ℝ) : ℝ :=
  (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

def countMass (μ : Law) (n k : ℕ) : ℝ :=
  ∫ p : unitInterval, countProbability n k p ∂(μ : Measure unitInterval)

def SameCounts (μ ν : Law) (n : ℕ) : Prop :=
  ∀ k, k ≤ n → countMass μ n k = countMass ν n k

/-- A finite collection of complete routing histories, with a p-independent
coalescence/observation coefficient for each history. -/
def routingLikelihood {S : Type*} [Fintype S] (left right : S → ℕ)
    (coefficient : S → ℝ) (p : ℝ) : ℝ :=
  ∑ s, coefficient s * p ^ left s * (1 - p) ^ right s

def routingAverage {S : Type*} [Fintype S] (μ : Law) (left right : S → ℕ)
    (coefficient : S → ℝ) : ℝ :=
  ∫ p : unitInterval, routingLikelihood left right coefficient p ∂(μ : Measure unitInterval)

/-- The six routes for two sampled hybrid-descendant lineages: they either merge
before the pulse and choose one parent, or survive and choose their parents separately. -/
inductive PulseHistory where
  | mergedLeft | mergedRight | leftLeft | leftRight | rightLeft | rightRight
  deriving DecidableEq, Fintype

def historyWeight (c p : ℝ) : PulseHistory → ℝ
  | .mergedLeft => c * p
  | .mergedRight => c * (1 - p)
  | .leftLeft => (1 - c) * p * p
  | .leftRight => (1 - c) * p * (1 - p)
  | .rightLeft => (1 - c) * (1 - p) * p
  | .rightRight => (1 - c) * (1 - p) * (1 - p)

/-- An arbitrary conditional likelihood of an observation given the complete route.
It may include all subsequent coalescent history and sequence evolution. -/
def pulseLikelihood (c : ℝ) (K : PulseHistory → ℝ) (p : ℝ) : ℝ :=
  ∑ h, historyWeight c p h * K h

def pulseAverage (μ : Law) (c : ℝ) (K : PulseHistory → ℝ) : ℝ :=
  ∫ p : unitInterval, pulseLikelihood c K p ∂(μ : Measure unitInterval)

def oneLikelihood (K : Bool → ℝ) (p : ℝ) : ℝ := p * K true + (1 - p) * K false

def oneAverage (μ : Law) (K : Bool → ℝ) : ℝ :=
  ∫ p : unitInterval, oneLikelihood K p ∂(μ : Measure unitInterval)

/-- The early-coalescence observation for one hybrid and one donor sample. -/
def crossProbability (a p : ℝ) : ℝ := a * p

/-- The early-coalescence observation for two hybrid samples, derived from the six routes. -/
def withinEmission (a b : ℝ) : PulseHistory → ℝ
  | .mergedLeft | .mergedRight => 1
  | .leftLeft => a
  | .rightRight => b
  | .leftRight | .rightLeft => 0

def withinProbability (c a b p : ℝ) : ℝ :=
  c + (1 - c) * (a * p ^ 2 + b * (1 - p) ^ 2)

def crossAverage (μ : Law) (a : ℝ) : ℝ :=
  ∫ p : unitInterval, crossProbability a p ∂(μ : Measure unitInterval)

def withinAverage (μ : Law) (c a b : ℝ) : ℝ :=
  ∫ p : unitInterval, withinProbability c a b p ∂(μ : Measure unitInterval)

def variance (μ : Law) : ℝ := moment μ 2 - moment μ 1 ^ 2

def supportPoint (μ : Law) : ℝ := by
  classical
  exact if moment μ 1 = 0 then 0 else moment μ 2 / moment μ 1

def supportWeight (μ : Law) : ℝ := by
  classical
  exact if moment μ 1 = 0 then 0 else moment μ 1 ^ 2 / moment μ 2

/-- A probability measure, with mass w at x and 1-w at zero. -/
def twoPointLaw (x w : unitInterval) : Law :=
  ⟨bernoulliMeasure x 0 w, inferInstance⟩

def quarter : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
def threeQuarters : unitInterval := ⟨3 / 4, by constructor <;> norm_num⟩
def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
def eighth : unitInterval := ⟨1 / 8, by constructor <;> norm_num⟩
def twoThirds : unitInterval := ⟨2 / 3, by constructor <;> norm_num⟩
def nineThirteenths : unitInterval := ⟨9 / 13, by constructor <;> norm_num⟩

def exampleLawA : Law := ⟨bernoulliMeasure threeQuarters quarter half, inferInstance⟩
def exampleLawB : Law := ⟨bernoulliMeasure twoThirds eighth nineThirteenths, inferInstance⟩

end InheritanceMoments
