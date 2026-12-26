import TailRate.Main

open MeasureTheory Filter Set
open scoped BigOperators

namespace TailRateChallenge
open TailRate

/-- Lemma 1. -/
theorem integral_relative_error {alpha : Type*} [MeasurableSpace alpha]
    (nu : Measure alpha) (f g : alpha → ℝ) (eps : ℝ)
    (hf : Integrable f nu) (hg : Integrable g nu)
    (hpoint : ∀ᵐ y ∂nu, |f y - g y| ≤ eps * g y)
    (hG : 0 < ∫ y, g y ∂nu) :
    |(∫ y, f y ∂nu) / (∫ y, g y ∂nu) - 1| ≤ eps := by
  exact TailRate.integral_relative_error nu f g eps hf hg hpoint hG

/-- Lemma 2. -/
theorem relative_error_compose (F G A eps delta : ℝ)
    (hG : 0 < G) (hA : 0 < A) (heps : 0 ≤ eps) (hdelta : 0 ≤ delta)
    (hFG : |F / G - 1| ≤ eps) (hGA : |G / A - 1| ≤ delta) :
    |F / A - 1| ≤ eps + delta + eps * delta := by
  exact TailRate.relative_error_compose F G A eps delta hG hA heps hdelta hFG hGA

/-- Theorem 3. -/
theorem tail_rate (f g : ℝ → ℝ) (A C lam x : ℝ)
    (hC : 0 ≤ C) (hlam : 0 ≤ lam) (hx : 1 ≤ x)
    (h : TailInputs f g A C lam x) :
    |tailIntegral f x / A - 1| ≤ (C + lam + C * lam) / Real.sqrt x := by
  exact TailRate.tail_rate f g A C lam x hC hlam hx h

/-- Corollary 4. -/
theorem eventual_tail_rate (f g A : ℝ → ℝ) (C lam x0 : ℝ)
    (hC : 0 ≤ C) (hlam : 0 ≤ lam)
    (h : ∀ x, x0 ≤ x → TailInputs f g (A x) C lam x) :
    ∀ᶠ x in atTop,
      |tailIntegral f x / A x - 1| ≤ (C + lam + C * lam) / Real.sqrt x := by
  exact TailRate.eventual_tail_rate f g A C lam x0 hC hlam h

/-- Lemma 5(a). -/
theorem hwang_normalization (mu x : ℝ) (hmu : 0 < mu) (hx : 0 < x) :
    amplitude (mu ^ 2) x =
      (Real.sqrt (2 / Real.pi) * mu) / Real.sqrt x *
        Real.exp (-x / (2 * mu ^ 2)) := by
  exact TailRate.hwang_normalization mu x hmu hx

/-- Lemma 5(b). -/
theorem spectral_factor_scale {n : ℕ} (lam c : ℝ) (w : Fin n → ℝ)
    (hlam : 0 < lam) (hc : 0 < c) (hw : ∀ i, w i < lam) :
    spectralFactor (c * lam) (fun i => c * w i) = spectralFactor lam w := by
  exact TailRate.spectral_factor_scale lam c w hlam hc hw

/-- Theorem 6(a). -/
theorem star_depths_pos (lam eps : ℝ) (hlam : 0 < lam)
    (heps : 0 < eps) (heps1 : eps < 1) :
    ∀ i, 0 < starDepths lam eps i := by
  exact TailRate.star_depths_pos lam eps hlam heps heps1

/-- Theorem 6(b). -/
theorem centered_star_eq (lam eps : ℝ) :
    centeredStar lam eps = starMatrix lam eps := by
  exact TailRate.centered_star_eq lam eps

/-- Theorem 6(c). -/
theorem star_characteristic (lam eps t : ℝ) :
    Matrix.det (t • (1 : Matrix (Fin 3) (Fin 3) ℝ) - centeredStar lam eps) =
      t * (t - lam) * (t - lam * (1 - eps)) := by
  exact TailRate.star_characteristic lam eps t

/-- Theorem 6(d). -/
theorem physical_star_normalization (lam eps : ℝ) :
    (1/2 : ℝ) •
      (centering * Matrix.diagonal (fun i => 2 * starDepths lam eps i) * centering)
      = centeredStar lam eps := by
  exact TailRate.physical_star_normalization lam eps

/-- Theorem 7. -/
theorem rank_two_ratio_small (nu : Measure (ℝ × ℝ)) [IsProbabilityMeasure nu]
    (lam x delta : ℝ) (hlam : 0 < lam) (hx : 0 < x) (hdelta : 0 < delta) :
    ∃ eps : ℝ, 0 < eps ∧ eps < 1 ∧
      rankTwoTail nu lam eps x / rankTwoLeading lam eps x < delta := by
  exact TailRate.rank_two_ratio_small nu lam x delta hlam hx hdelta

/-- Corollary 8. -/
theorem no_uniform_half_error (nu : Measure (ℝ × ℝ)) [IsProbabilityMeasure nu]
    (lam x : ℝ) (hlam : 0 < lam) (hx : 0 < x) :
    ∃ eps : ℝ, 0 < eps ∧ eps < 1 ∧
      (1/2 : ℝ) < |rankTwoTail nu lam eps x / rankTwoLeading lam eps x - 1| := by
  exact TailRate.no_uniform_half_error nu lam x hlam hx

end TailRateChallenge
