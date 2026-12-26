import LogDetBias.Defs

open LogDetBias

namespace LogDetBiasChallenge

theorem jc_mean_is_polynomial (n : ℕ) (estimate : (Fin n → BasePair) → ℝ) :
    ∃ b : Polynomial ℝ, b.natDegree ≤ n ∧ ∀ s : ℝ,
      expectation n (jcSiteMass s) estimate = b.eval s := by
  sorry

theorem realizes_binomial_polynomial (n : ℕ) (b : Polynomial ℝ) (h : b.natDegree ≤ n)
    (p : ℝ) :
    binomialMean n p (realizePolynomial n b) = b.eval p := by
  sorry

theorem logdet_no_unbiased (n : ℕ) (l r : ℝ)
    (hl : 0 < l) (hlr : l < r) (hr : r ≤ 1)
    (estimate : (Fin n → BasePair) → ℝ) :
    ∃ s ∈ Set.Ioo l r, expectation n (jcSiteMass s) estimate ≠ centeredLogDet s := by
  sorry

theorem gamma_jc_no_unbiased (n : ℕ) (a l r : ℝ)
    (ha : 0 < a) (hl : 0 < l) (hlr : l < r) (hr : r ≤ 1)
    (estimate : (Fin n → BasePair) → ℝ) :
    ∃ s ∈ Set.Ioo l r, expectation n (jcSiteMass s) estimate ≠ 3 * gammaInverse a s := by
  sorry

theorem jc_uniform_bias_lower (n : ℕ) (delta : ℝ) (hd : 0 < delta) (hd1 : delta < 1)
    (estimate : (Fin n → BasePair) → ℝ) :
    ∃ s ∈ Set.Icc delta 1,
      (3 * Real.pi / 2) * rho delta ^ (n + 1) / ((n : ℝ) + 1) ≤
        |expectation n (jcSiteMass s) estimate - centeredLogDet s| := by
  sorry

theorem jc_uniform_bias_upper (n : ℕ) (delta : ℝ) (hd : 0 < delta) (hd1 : delta < 1)
    (s : ℝ) (hs : s ∈ Set.Icc delta 1) :
    |binomialMean n (3 * (1 - s) / 4) (realizePolynomial n (chebyshevLogApprox n delta))
      - centeredLogDet s| ≤
      6 * rho delta ^ (n + 1) / (((n : ℝ) + 1) * (1 - rho delta)) := by
  sorry

theorem k80_products (u₁ v₁ u₂ v₂ : ℝ) :
    k80FromRetentions u₁ v₁ * k80FromRetentions u₂ v₂ =
      k80FromRetentions (u₁ * u₂) (v₁ * v₂) := by
  sorry

theorem gamma_corrects_path (a u v wU wV : ℝ)
    (ha : 0 < a) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    wU * gammaInverse a (gammaLaplace a u) + wV * gammaInverse a (gammaLaplace a v) =
      wU * u + wV * v := by
  sorry

theorem gamma_expectation (n degree : ℕ) (h : degree ≤ n) (a wU wV p q : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hprob : p + q ≤ 1) :
    expectation n (categoryMass p q) (gammaEstimate a wU wV degree) =
      (Finset.range degree).sum fun k =>
        gammaCoefficient a (k + 1) *
          (wU * (2 * q) ^ (k + 1) + wV * (2 * p + q) ^ (k + 1)) := by
  sorry

theorem gamma_one_bias (n degree : ℕ) (h : degree ≤ n) (wU wV p q : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hU : 2 * q < 1) (hV : 2 * p + q < 1) :
    gammaTarget 1 wU wV p q -
      expectation n (categoryMass p q) (gammaEstimate 1 wU wV degree) =
        wU * (2 * q) ^ (degree + 1) / (1 - 2 * q) +
        wV * (2 * p + q) ^ (degree + 1) / (1 - (2 * p + q)) := by
  sorry

theorem gamma_uniform_bias (n degree : ℕ) (h : degree ≤ n) (a wU wV p q zMax : ℝ)
    (ha : 0 < a) (hp : 0 ≤ p) (hq : 0 ≤ q) (hz : 0 ≤ zMax) (hz1 : zMax < 1)
    (hU : 2 * q ≤ zMax) (hV : 2 * p + q ≤ zMax)
    (hRatio : gammaTailRatio a zMax degree < 1) :
    |gammaTarget a wU wV p q -
      expectation n (categoryMass p q) (gammaEstimate a wU wV degree)| ≤
      (|wU| + |wV|) * gammaCoefficient a (degree + 1) * zMax ^ (degree + 1) /
        (1 - gammaTailRatio a zMax degree) := by
  sorry

end LogDetBiasChallenge
