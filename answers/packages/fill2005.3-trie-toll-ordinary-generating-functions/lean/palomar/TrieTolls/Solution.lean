module

public import TrieTolls.Main

open scoped BigOperators Topology

@[expose] public section

open Filter

namespace TrieTollsChallenge

open TrieTolls

/-- Theorem 1 (mean recurrence and uniqueness). -/
theorem mean_recurrence {size : ℕ} (source : Source size) (h : ℕ → ℝ)
    (hh : Admissible h) :
    SatisfiesRecurrence source h (mean source h) ∧
      ∀ c, SatisfiesRecurrence source h c → c = mean source h := by
  exact TrieTolls.mean_recurrence source h hh

/-- Theorem 1 (ordinary geometric transform and its prefix sum). -/
theorem ordinary_geometric_transform {size : ℕ}
    (source : Source size) (h : ℕ → ℝ) (hh : Admissible h)
    (x : ℝ) (hx : 0 ≤ x) :
    mixedMean source h x =
        geometricAverage h x + ∑ a, mixedMean source h (source.probability a * x) ∧
      mixedMean source h x =
        ∑' word : List (Fin size), geometricAverage h (prefixProbability source word * x) := by
  exact TrieTolls.ordinary_geometric_transform source h hh x hx

/-- Theorem 2(i) (superlinear powers). -/
theorem superlinear_limit {size : ℕ} (source : Source size) (alpha : ℝ)
    (ha : 1 < alpha) :
    Tendsto (fun n : ℕ =>
      mean source (powerToll alpha) n / Real.rpow (n : ℝ) alpha)
      atTop (𝓝 (1 / (1 - powerSum source alpha))) ∧
    Tendsto (fun x : ℝ => mixedMean source (powerToll alpha) x / Real.rpow x alpha)
      atTop (𝓝 (Real.Gamma (alpha + 1) / (1 - powerSum source alpha))) := by
  exact TrieTolls.superlinear_limit source alpha ha

/-- Theorem 2(ii) (linear toll). -/
theorem linear_limit {size : ℕ} (source : Source size) :
    Tendsto (fun n : ℕ =>
      mean source (powerToll 1) n / ((n : ℝ) * Real.log (n : ℝ)))
      atTop (𝓝 (1 / entropy source)) ∧
    Tendsto (fun x : ℝ => mixedMean source (powerToll 1) x / (x * Real.log x))
      atTop (𝓝 (1 / entropy source)) := by
  exact TrieTolls.linear_limit source

/-- Theorem 2(iii) (nonarithmetic source). -/
theorem nonarithmetic_limit {size : ℕ} (source : Source size)
    (h : ℕ → ℝ) (hh : SublinearToll h)
    (nonarithmetic : ¬ ∃ d, IsLattice source d) :
    Tendsto (fun n : ℕ => mean source h n / (n : ℝ))
      atTop (𝓝 (linearConstant source h)) ∧
    Tendsto (fun x : ℝ => mixedMean source h x / x)
      atTop (𝓝 (linearConstant source h)) := by
  exact TrieTolls.nonarithmetic_limit source h hh nonarithmetic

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
  exact TrieTolls.arithmetic_limit source h hh d hd

end TrieTollsChallenge
