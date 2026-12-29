module

public import StarVariance.SeriesDefs

@[expose] public section
namespace StarVariance

/-! Comparison of convergent Hermite expansions in the normalization of Klaassen and Wellner (1997), Section 6. -/

theorem hermiteTerm_nonneg (a : ℕ → ℝ) (rho : ℝ) (hrho : 0 ≤ rho) (k : ℕ) :
    0 ≤ hermiteTerm a rho k := by
  exact mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    (pow_nonneg hrho _)

theorem hermiteTerm_mono (a : ℕ → ℝ) {s r : ℝ}
    (hs : 0 ≤ s) (hsr : s ≤ r) (k : ℕ) :
    hermiteTerm a s k ≤ hermiteTerm a r k := by
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hsr _)
    (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))

theorem hermiteTerm_zero (a : ℕ → ℝ) (rho : ℝ) :
    hermiteTerm a rho 0 = (a 0) ^ 2 / 2 * rho ^ 2 := by
  norm_num [hermiteTerm]

/-- The degree-two term gives an explicit lower bound for the covariance gap.
    Both convergent series representations are visible hypotheses. -/
theorem hermite_series_gap (a : ℕ → ℝ) {s r Cs Cr : ℝ}
    (hs : 0 ≤ s) (hsr : s ≤ r)
    (hS : HasSum (hermiteTerm a s) Cs)
    (hR : HasSum (hermiteTerm a r) Cr) :
    (a 0) ^ 2 / 2 * (r ^ 2 - s ^ 2) ≤ Cr - Cs := by
  have hdiff : HasSum (fun k => hermiteTerm a r k - hermiteTerm a s k)
      (Cr - Cs) := hR.sub hS
  calc
    (a 0) ^ 2 / 2 * (r ^ 2 - s ^ 2) =
        hermiteTerm a r 0 - hermiteTerm a s 0 := by
      rw [hermiteTerm_zero, hermiteTerm_zero]
      ring
    _ ≤ Cr - Cs := le_hasSum hdiff 0
      (fun k _ => sub_nonneg.mpr (hermiteTerm_mono a hs hsr k))

/-- A nonzero positive degree-two coefficient makes the comparison strict. -/
theorem hermite_series_strict (a : ℕ → ℝ) {s r Cs Cr : ℝ}
    (hs : 0 ≤ s) (hsr : s < r) (ha : 0 < a 0)
    (hS : HasSum (hermiteTerm a s) Cs)
    (hR : HasSum (hermiteTerm a r) Cr) : Cs < Cr := by
  have hsq : s ^ 2 < r ^ 2 := pow_lt_pow_left₀ hsr hs (by norm_num)
  have hlead : 0 < (a 0) ^ 2 / 2 * (r ^ 2 - s ^ 2) :=
    mul_pos (div_pos (sq_pos_of_pos ha) (by norm_num)) (sub_pos.mpr hsq)
  have hgap := hermite_series_gap a hs hsr.le hS hR
  linarith

/-- The first coefficient gives a strict quantitative gap for the specified radial expansions. -/
theorem radial_tail_certificate (a : ℕ → ℝ) {c s r Cs Cr : ℝ}
    (hc : 0 < c) (hs : 0 ≤ s) (hsr : s < r)
    (ha : a 0 = (c / 2) * Real.exp (-c / 2))
    (hS : HasSum (hermiteTerm a s) Cs)
    (hR : HasSum (hermiteTerm a r) Cr) :
    ((c / 2) * Real.exp (-c / 2)) ^ 2 / 2 * (r ^ 2 - s ^ 2) ≤ Cr - Cs ∧
      Cs < Cr := by
  have hapos : 0 < a 0 := by
    rw [ha]
    exact mul_pos (div_pos hc (by norm_num)) (Real.exp_pos _)
  constructor
  · simpa only [ha] using hermite_series_gap a hs hsr.le hS hR
  · exact hermite_series_strict a hs hsr hapos hS hR

end StarVariance
