module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open scoped BigOperators

namespace RateMoment

structure RateLaw (ι : Type*) [Fintype ι] where
  weight : ι → ℝ
  rate : ι → ℝ
  weight_nonneg : ∀ i, 0 ≤ weight i
  rate_nonneg : ∀ i, 0 ≤ rate i
  total : ∑ i, weight i = 1
  mean : ∑ i, weight i * rate i = 1

variable {ι : Type*} [Fintype ι]

def secondMoment (μ : RateLaw ι) : ℝ := ∑ i, μ.weight i * μ.rate i ^ 2

def correlation (μ : RateLaw ι) (t : ℝ) : ℝ :=
  ∑ i, μ.weight i * Real.exp (-t * μ.rate i)

def tiltedSlope (μ : RateLaw ι) (t : ℝ) : ℝ :=
  ∑ i, μ.weight i * μ.rate i * Real.exp (-t * μ.rate i)

/-- Every active category has a positive rate. -/
def Positive (μ : RateLaw ι) : Prop :=
  ∀ i, 0 < μ.weight i → 0 < μ.rate i

def upperEnvelope (M t : ℝ) : ℝ :=
  1 - 1 / M + Real.exp (-M * t) / M

/-- Feasibility with a nonnegative finite rate law. -/
def Attainable (M t c : ℝ) : Prop :=
  0 ≤ t ∧ ∃ (n : ℕ) (μ : RateLaw (Fin n)),
    secondMoment μ ≤ M ∧ correlation μ t = c

def PositiveAttainable (M t c : ℝ) : Prop :=
  0 ≤ t ∧ ∃ (n : ℕ) (μ : RateLaw (Fin n)),
    Positive μ ∧ secondMoment μ ≤ M ∧ correlation μ t = c

def NoisyAttainable (M t y ε : ℝ) : Prop :=
  0 ≤ t ∧ ∃ (n : ℕ) (μ : RateLaw (Fin n)),
    secondMoment μ ≤ M ∧ |correlation μ t - y| ≤ ε

/-- The two probabilities of a binary root-to-tip contrast. -/
def sameProbability (μ : RateLaw ι) (t : ℝ) : ℝ := (1 + correlation μ t) / 2

def differentProbability (μ : RateLaw ι) (t : ℝ) : ℝ := (1 - correlation μ t) / 2

end RateMoment
