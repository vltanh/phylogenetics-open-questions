module

public import QuartetSampling.Main

@[expose] public section

open scoped BigOperators
open Filter

namespace QuartetSamplingChallenge

open QuartetSampling

/-- Theorem 1: the induced arm counts are uniform conditional on their total. -/
theorem uniform_arm_compositions {r : ℕ} (shape : Shape) (m : Arm → ℕ)
    (positive : ∀ i, 0 < m i) :
    countMass (r := r) shape m =
      totalMass r (∑ i, m i) / (((∑ i, m i) - 1).choose 4 : ℝ) := by
  exact QuartetSampling.uniform_arm_compositions shape m positive

/-- Theorem 1: summing lengths and retaining the focal tips preserves the site law. -/
theorem stationary_jc_restriction {r : ℕ} (shape : Shape) (h : History r)
    (length : EdgeId r → ℝ) (nonneg : ∀ e, 0 ≤ length e) (p : Pattern) :
    fullMarginal shape h length p = quartetMass shape (inducedLengths shape h length) p := by
  exact QuartetSampling.stationary_jc_restriction shape h length nonneg p

/-- Theorem 2: exact rising factorial moments before passage to the limit. -/
theorem total_rising_moments (r q : ℕ) :
    (∑ s : Fin (2 * r + 6), totalMass r s.val * rising s.val q) =
      rising 5 q * ∏ i : Fin r, (1 + (q : ℝ) / (2 * i.val + 5 : ℕ)) := by
  exact QuartetSampling.total_rising_moments r q

/-- Theorem 2: convergence of the normalized total to the chi-six CDF. -/
theorem total_chi_six (x : ℝ) :
    Tendsto (fun r => totalCDF r x) atTop (nhds (chiSixCDF x)) := by
  exact QuartetSampling.total_chi_six x

/-- Theorem 2: joint total CDF and simplex survival probabilities factor in the limit. -/
theorem joint_count_limit (shape : Shape) (x : ℝ) (bounds : Arm → ℝ)
    (nonneg : ∀ j, 0 ≤ bounds j) :
    Tendsto (fun r => jointCountProbability r shape x bounds) atTop
      (nhds (chiSixCDF x * (max 0 (1 - ∑ j, bounds j))^4)) := by
  exact QuartetSampling.joint_count_limit shape x bounds nonneg

/-- Theorem 2: finite-law path length sums concentrate around their conditional means. -/
theorem induced_length_concentration {m : ℕ} (law : EdgeLaw m) (shape : Shape)
    (epsilon : ℝ) (positive : 0 < epsilon) :
    Tendsto (fun r => lengthDeviation r law shape epsilon) atTop (nhds 0) := by
  exact QuartetSampling.induced_length_concentration law shape epsilon positive

/-- Theorem 3: chance performance at subexponential lengths for finite input length laws. -/
theorem subexponential_chance {m : ℕ} (law : EdgeLaw m) (a b : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (bounds : Bounded law a b)
    (k : ℕ → ℕ) (positive : ∀ r, 0 < k r)
    (rules : ∀ r, Rule (k r)) (valid : ∀ r, IsRule (rules r))
    (small : Tendsto (fun r => Real.log (k r : ℝ) / sqrtTaxa r) atTop (nhds 0)) :
    Tendsto (fun r => averageSuccess (r := r) law (rules r)) atTop
      (nhds (1 / 3 : ℝ)) := by
  exact QuartetSampling.subexponential_chance law a b ha hab bounds k positive rules valid small

/-- Theorem 3: exponential lower and four-point upper thresholds for a fixed target. -/
theorem exponential_site_threshold {m : ℕ} (law : EdgeLaw m) (a b p : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (bounds : Bounded law a b)
    (hp : 1 / 3 < p) (hp' : p < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ r in atTop,
      (∀ k : ℕ, 0 < k → (k : ℝ) ≤ Real.exp (c * sqrtTaxa r) →
        ∀ rule : Rule k, IsRule rule → averageSuccess (r := r) law rule < p) ∧
      (∀ k : ℕ, Real.exp (C * sqrtTaxa r) ≤ (k : ℝ) →
        p ≤ averageSuccess (r := r) law (fourPoint (k := k))) := by
  exact QuartetSampling.exponential_site_threshold law a b p ha hab bounds hp hp'

end QuartetSamplingChallenge
