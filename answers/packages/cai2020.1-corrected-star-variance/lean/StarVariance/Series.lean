import StarVariance.SeriesDefs

namespace StarVariance

/-!
Conditional analytic certificate for the paper's Gaussian bridge.

Klaassen and Wellner (1997), Section 6, equations (6.84), (6.88), and
(6.93), give the Hermite normalization and covariance expansion:
https://sites.stat.washington.edu/jaw/JAW-papers/jaw-klaassen-97Berntxt.pdf

The Gaussian-to-Hermite identification is an explicit `HasSum` assumption below;
it is not an axiom, and no covariance monotonicity is assumed. For a radial tail
at threshold c, the analytic coefficient calculation is
  E[1_{X^2+Y^2>c} (X^2-1)] = (c/2) exp(-c/2).
That calculation is likewise displayed as a coefficient hypothesis in the final
certificate, rather than claimed as a formalized Gaussian integral.
-/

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

/-- Conditional radial-tail certificate. The hypotheses expose both the standard
    Hermite expansion and the elementary Gaussian coefficient evaluation.
    There is no assumed monotonicity, comparison conclusion, or new axiom. -/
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
