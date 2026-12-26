module

public import Mathlib

/-! The cost sums a toll of the number of keys at each trie prefix, taking
zero for zero or one key. The expected cost is represented by the explicit
sum of binomial prefix occupancies from Theorem 1. Sampling a geometric
number of keys gives the transformed ordinary generating function. For power
tolls the leading scale changes at exponent one. For sublinear powers and a
logarithm, arithmetic letter sources have two periodic limits connected by
a Gamma multiplier. All logarithms are natural. -/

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

namespace TrieTollsChallenge

open TrieTolls

/-- Theorem 1 (mean recurrence and uniqueness). -/
theorem mean_recurrence {size : ℕ} (source : Source size) (h : ℕ → ℝ)
    (hh : Admissible h) :
    SatisfiesRecurrence source h (mean source h) ∧
      ∀ c, SatisfiesRecurrence source h c → c = mean source h := by
  sorry

/-- Theorem 1 (ordinary geometric transform and its prefix sum). -/
theorem ordinary_geometric_transform {size : ℕ}
    (source : Source size) (h : ℕ → ℝ) (hh : Admissible h)
    (x : ℝ) (hx : 0 ≤ x) :
    mixedMean source h x =
        geometricAverage h x + ∑ a, mixedMean source h (source.probability a * x) ∧
      mixedMean source h x =
        ∑' word : List (Fin size), geometricAverage h (prefixProbability source word * x) := by
  sorry

/-- Theorem 2(i) (superlinear powers). -/
theorem superlinear_limit {size : ℕ} (source : Source size) (alpha : ℝ)
    (ha : 1 < alpha) :
    Tendsto (fun n : ℕ =>
      mean source (powerToll alpha) n / Real.rpow (n : ℝ) alpha)
      atTop (𝓝 (1 / (1 - powerSum source alpha))) ∧
    Tendsto (fun x : ℝ => mixedMean source (powerToll alpha) x / Real.rpow x alpha)
      atTop (𝓝 (Real.Gamma (alpha + 1) / (1 - powerSum source alpha))) := by
  sorry

/-- Theorem 2(ii) (linear toll). -/
theorem linear_limit {size : ℕ} (source : Source size) :
    Tendsto (fun n : ℕ =>
      mean source (powerToll 1) n / ((n : ℝ) * Real.log (n : ℝ)))
      atTop (𝓝 (1 / entropy source)) ∧
    Tendsto (fun x : ℝ => mixedMean source (powerToll 1) x / (x * Real.log x))
      atTop (𝓝 (1 / entropy source)) := by
  sorry

/-- Theorem 2(iii) (nonarithmetic source). -/
theorem nonarithmetic_limit {size : ℕ} (source : Source size)
    (h : ℕ → ℝ) (hh : SublinearToll h)
    (nonarithmetic : ¬ ∃ d, IsLattice source d) :
    Tendsto (fun n : ℕ => mean source h n / (n : ℝ))
      atTop (𝓝 (linearConstant source h)) ∧
    Tendsto (fun x : ℝ => mixedMean source h x / x)
      atTop (𝓝 (linearConstant source h)) := by
  sorry

/-- Theorem 2(iii) (arithmetic source, with averages and Fourier multiplier). -/
theorem arithmetic_limit {size : ℕ} (source : Source size)
    (h : ℕ → ℝ) (hh : SublinearToll h) (d : ℝ) (hd : HasSpan source d) :
    let pc := profile source (poissonAverage h) d
    let pf := profile source (geometricAverage h) d
    Tendsto (fun n : ℕ => mean source h n / (n : ℝ) - pc (Real.log (n : ℝ)))
      atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => mixedMean source h x / x - pf (Real.log x))
      atTop (𝓝 0) ∧
    Continuous pc ∧ Continuous pf ∧ Function.Periodic pc d ∧ Function.Periodic pf d ∧
    fourierCoefficient pc d 0 = (linearConstant source h : ℂ) ∧
    fourierCoefficient pf d 0 = (linearConstant source h : ℂ) ∧
    ∀ j : ℤ, fourierCoefficient pf d j =
      Complex.Gamma (2 + (frequency d j : ℂ) * Complex.I) * fourierCoefficient pc d j := by
  sorry

end TrieTollsChallenge
