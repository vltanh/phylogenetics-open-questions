import AffineBoundary.Defs

noncomputable section

open scoped BigOperators ENNReal Topology

namespace AffineBoundaryChallenge

open AffineBoundary

theorem integrated_burst_pgf (μ γ q t z : ℝ)
    (hm : 0 < μ) (hg : 0 < γ) (hq : 0 < q) (hq1 : q < 1)
    (ht : 0 ≤ t) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    integralPGF μ γ q t z = exponentPGF q (Real.exp (-μ * t)) (γ / (μ * q)) z := by
  sorry

theorem prefix_cocycle (q p u z : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hu0 : 0 ≤ u) (hz1 : z ≤ 1) :
    prefixPGF q u z * prefixPGF q p (thinning u z) = prefixPGF q (p * u) z := by
  have hz : 1 - q * z ≠ 0 := ne_of_gt (by nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hz1)])
  have hb : thinning u z ≤ 1 := by
    unfold thinning
    nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hz1)]
  have hthin : 1 - q * thinning u z ≠ 0 :=
    ne_of_gt (by nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hb)])
  unfold prefixPGF
  field_simp [hz, hthin] <;> unfold thinning <;> ring

theorem str_ck {α : Type} [Fintype α]
    (q p u : ℝ≥0∞) (hq : q < 1) (hp : p ≤ 1) (hu : u ≤ 1)
    (π : α → ℝ≥0∞) (A B : α → α → ℝ≥0∞)
    (hπ : ∑ a : α, π a = 1) (hA : IsStochastic A) (hB : IsStochastic B)
    (hAπ : IsStationary π A) (hBπ : IsStationary π B) (x y : List α) :
    (∑' z : List α, wordKernel q p π A x z * wordKernel q u π B z y) =
      wordKernel q (p * u) π (matrixProduct A B) x y := by
  sorry

theorem three_coefficients (a q r : ℝ) :
    normalizedFirst a q r * normalizedThird a q r - (normalizedSecond a q r)^2 =
      a^2 * (q - r)^4 * (1 - a^2) / 12 := by
  simp only [normalizedThird, normalizedSecond, normalizedFirst]
  ring

theorem rational_exponent (q p a : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (ha : 0 < a) :
    RationalGerm (exponentPGF q p a) ↔ ∃ n : ℕ, 0 < n ∧ a = n := by
  sorry

theorem large_descendant_rate_zero (law : ℝ → ℕ → ℝ) (hgeo : PositiveGeometric law)
    (hone : Filter.Tendsto (fun t => law t 1) (𝓝[>] (0 : ℝ)) (𝓝 1))
    (rateTwo : ℝ) (htwo : Filter.Tendsto (fun t => law t 2 / t) (𝓝[>] (0 : ℝ)) (𝓝 rateTwo))
    (k : ℕ) (hk : 3 ≤ k) :
    Filter.Tendsto (fun t => law t k / t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  sorry

end AffineBoundaryChallenge
