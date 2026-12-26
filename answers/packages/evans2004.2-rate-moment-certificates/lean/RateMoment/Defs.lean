import Mathlib

/-! Canonical definitions for the finite-rate, single-correlation problem.

The rate law has arbitrary finite support, nonnegative rates, and mean one.  The
mean normalization fixes the otherwise confounded scale of rate and time.  Nothing
in these definitions assumes a Laplace envelope or an identifiability conclusion.
-/

noncomputable section
open scoped BigOperators

-- BEGIN SHARED DEFINITIONS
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

/-- Zero-weight categories do not count as part of the support. -/
def Positive (μ : RateLaw ι) : Prop :=
  ∀ i, 0 < μ.weight i → 0 < μ.rate i

def upperEnvelope (M t : ℝ) : ℝ :=
  1 - 1 / M + Real.exp (-M * t) / M

/-- A finite rate law of any number of categories can realize this correlation. -/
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
-- END SHARED DEFINITIONS
