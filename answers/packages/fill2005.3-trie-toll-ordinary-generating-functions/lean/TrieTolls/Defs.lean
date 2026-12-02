module

public import Mathlib

open scoped BigOperators Topology

@[expose] public section

open Filter

-- BEGIN SHARED DEFINITIONS
namespace TrieTolls

/-- A nondegenerate memoryless source on a finite alphabet. -/
structure Source (size : ℕ) where
  atLeastTwo : 2 ≤ size
  probability : Fin size → ℝ
  positive : ∀ a, 0 < probability a
  sum_one : ∑ a, probability a = 1

variable {size : ℕ}

/-- A nonnegative size toll of at most polynomial growth, suspended at empty and singleton nodes. -/
def Admissible (h : ℕ → ℝ) : Prop :=
  h 0 = 0 ∧ h 1 = 0 ∧ (∀ n, 0 ≤ h n) ∧
    ∃ (M : ℝ) (degree : ℕ), 0 ≤ M ∧ ∀ n, h n ≤ M * ((n : ℝ) + 1) ^ degree

noncomputable def powerToll (alpha : ℝ) (n : ℕ) : ℝ :=
  if n < 2 then 0 else Real.rpow (n : ℝ) alpha

noncomputable def logToll (n : ℕ) : ℝ :=
  if n < 2 then 0 else Real.log (n : ℝ)

noncomputable def prefixProbability (source : Source size) (word : List (Fin size)) : ℝ :=
  (word.map source.probability).prod

noncomputable def binomialAverage (h : ℕ → ℝ) (n : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) * h j

/-- The expected cost via the binomial occupancy of each finite prefix. -/
noncomputable def mean (source : Source size) (h : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑' word : List (Fin size), binomialAverage h n (prefixProbability source word)

def SatisfiesRecurrence (source : Source size) (h c : ℕ → ℝ) : Prop :=
  c 0 = 0 ∧ c 1 = 0 ∧ ∀ n, 2 ≤ n →
    c n = h n + ∑ a, binomialAverage c n (source.probability a)

noncomputable def ordinary (h : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑' n : ℕ, h n * z ^ n

noncomputable def geometricAverage (h : ℕ → ℝ) (x : ℝ) : ℝ :=
  ordinary h (x / (1 + x)) / (1 + x)

noncomputable def mixedMean (source : Source size) (h : ℕ → ℝ) (x : ℝ) : ℝ :=
  geometricAverage (mean source h) x

noncomputable def poissonAverage (h : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' j : ℕ, Real.exp (-x) * x ^ j / (j.factorial : ℝ) * h j

noncomputable def entropy (source : Source size) : ℝ :=
  -∑ a, source.probability a * Real.log (source.probability a)

noncomputable def powerSum (source : Source size) (alpha : ℝ) : ℝ :=
  ∑ a, Real.rpow (source.probability a) alpha

def IsLattice (source : Source size) (d : ℝ) : Prop :=
  0 < d ∧ ∀ a, ∃ k : ℤ, -Real.log (source.probability a) = d * (k : ℝ)

def HasSpan (source : Source size) (d : ℝ) : Prop :=
  IsLattice source d ∧ ∀ e, IsLattice source e → e ≤ d

def SublinearToll (h : ℕ → ℝ) : Prop :=
  h = logToll ∨ ∃ alpha : ℝ, 0 < alpha ∧ alpha < 1 ∧ h = powerToll alpha

noncomputable def linearConstant (source : Source size) (h : ℕ → ℝ) : ℝ :=
  (∑' k : ℕ, h (k + 2) / (((k : ℝ) + 2) * ((k : ℝ) + 1))) / entropy source

/-- Periodization of the renewal forcing, with span d. -/
noncomputable def profile
    (source : Source size) (v : ℝ → ℝ) (d t : ℝ) : ℝ :=
  d / entropy source * ∑' k : ℤ,
    Real.exp (-(t - (k : ℝ) * d)) * v (Real.exp (t - (k : ℝ) * d))

noncomputable def frequency (d : ℝ) (j : ℤ) : ℝ :=
  2 * Real.pi * (j : ℝ) / d

noncomputable def fourierCoefficient (p : ℝ → ℝ) (d : ℝ) (j : ℤ) : ℂ :=
  (1 / (d : ℂ)) * (∫ t in (0 : ℝ)..d,
    (p t : ℂ) * Complex.exp (-((frequency d j * t : ℝ) : ℂ) * Complex.I))

end TrieTolls
-- END SHARED DEFINITIONS
