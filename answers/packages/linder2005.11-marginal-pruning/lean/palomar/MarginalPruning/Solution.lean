module

public import MarginalPruning.Main

@[expose] public section

namespace MarginalPruningChallenge

open MeasureTheory MarginalPruning
open scoped BigOperators

/-- Theorem 1. Independent edge lengths can be integrated before pruning. -/
theorem integratedPruning {n m r : ℕ} (T : Tree n) (π : Fin r → ℝ)
    (obs : Fin (n+1) → Option (Word m r))
    (ν : Fin n → Measure ℝ) (prob : ∀ e, IsProbabilityMeasure (ν e))
    (P : Fin n → ℝ → Matrix (Fin r) (Fin r) ℝ)
    (meas : ∀ e a b, Measurable (fun t => P e t a b))
    (rows : ∀ e t, @stochastic 1 r (tensor (P e t))) :
    (∫ t : Fin n → ℝ, expansion T π obs (fun e => tensor (P e (t e))) ∂Measure.pi ν)
      = prune T π obs (fun e => average (ν e) (P e)) id := by
  exact MarginalPruning.integratedPruning T π obs ν prob P meas rows

/-- Theorem 1. The shared length produces one Laplace moment at each spectral sum. -/
theorem integratedSpectrum {m r : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (nonnegative : ∀ᵐ t ∂ν, 0 ≤ t)
    (P : ℝ → Matrix (Fin r) (Fin r) ℝ)
    (U W : Matrix (Fin r) (Fin r) ℝ) («λ» : Fin r → ℝ)
    (rates : ∀ a, 0 ≤ «λ» a)
    (spectral : ∀ t ≥ 0, ∀ x y,
      P t x y = ∑ a, U x a * Real.exp (-(t*«λ» a)) * W a y) :
    @average m r ν P = fromSpectrum U W (fun z => laplace ν (eigenSum «λ» z)) := by
  exact MarginalPruning.integratedSpectrum ν nonnegative P U W «λ» rates spectral

/-- Theorem 2. Summing over a child histogram gives the stated coefficient product. -/
theorem histogramCoefficient {m r g : ℕ} (group : Fin m → Fin g)
    (M : Matrix (Fin r) (Fin r) ℝ) (x : Word m r) (d : Fin g → Fin r → ℕ)
    (valid : ∀ i, ∑ a, d i a = groupSize group i) :
    (∑ y ∈ Finset.univ.filter (fun y : Word m r => histogram group y = d), tensor M x y)
      = ∏ i, coefficient M (histogram group x i) (d i) := by
  exact MarginalPruning.histogramCoefficient group M x d valid

/-- Corollary 3. Rational eigendata and exponential moments give a rational
likelihood, with CFN, JC69 and K2P as instances. -/
theorem exactExponentialPruning {n m r : ℕ} (T : Tree n) (π : Fin r → ℚ)
    (obs : Fin (n+1) → Option (Word m r))
    (U W : Fin n → Matrix (Fin r) (Fin r) ℚ) (α : Fin n → ℚ) (positive : ∀ e, 0 < α e)
    («λ» : Fin n → Fin r → ℚ) (nonnegative : ∀ e a, 0 ≤ «λ» e a) :
    (rationalLikelihood T π obs U W α «λ» : ℝ) =
      prune T (fun a => (π a : ℝ)) obs
        (fun e => fromSpectrum (fun a b => (U e a b : ℝ)) (fun a b => (W e a b : ℝ))
          (fun z => (α e : ℝ) / ((α e : ℝ) + eigenSum (fun a => («λ» e a : ℝ)) z))) id := by
  exact MarginalPruning.exactExponentialPruning T π obs U W α positive «λ» nonnegative

/-- Theorem 4. In the common stationary weighted norm, clipped pruning
accumulates at most the sum of the spectral errors. -/
theorem spectralError {n m r : ℕ} (T : Tree n) (π : Fin r → ℝ)
    (alphabet : 2 ≤ r) (sites : 1 ≤ m)
    (positive : ∀ a, 0 < π a) (normalized : ∑ a, π a = 1)
    (obs : Fin (n+1) → Option (Word m r))
    (U W : Fin n → Matrix (Fin r) (Fin r) ℝ)
    (orthogonal : ∀ e, orthonormal π (U e))
    (inverse : ∀ e, U e * W e = 1 ∧ W e * U e = 1)
    (moments estimates : Fin n → Word m r → ℝ) (δ : Fin n → ℝ)
    (unit : ∀ e z, 0 ≤ moments e z ∧ moments e z ≤ 1)
    (valid : ∀ e, stochastic (fromSpectrum (U e) (W e) (moments e)))
    (near : ∀ e z, |estimates e z - moments e z| ≤ δ e) :
    |prune T π obs (fun e => fromSpectrum (U e) (W e) (estimates e)) clip -
      prune T π obs (fun e => fromSpectrum (U e) (W e) (moments e)) id|
      ≤ ∑ e, δ e := by
  exact MarginalPruning.spectralError T π alphabet sites positive normalized obs U W orthogonal inverse moments estimates δ unit valid near

end MarginalPruningChallenge
