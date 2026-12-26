module

public import GrowthMigration.Defs

@[expose] public section

open scoped BigOperators

namespace GrowthMigration

universe u

theorem integrate_hazard (v g u : ℝ) (_hDelay : 0 ≤ u) :
    (∫ t in (0 : ℝ)..u, hazard v g t) = cumulativeHazard v g u := by
  by_cases hg : g = 0
  · subst g
    simp [hazard,cumulativeHazard]
    ring
  · rw [cumulativeHazard, ite_eq_right hg]
    have derivative (t : ℝ) : HasDerivAt (fun x : ℝ => v * Real.exp (g*x) / g)
        (hazard v g t) t := by
      have h := ((hasDerivAt_id t).const_mul g).exp.const_mul v |>.div_const g
      convert h using 1
      · rfl
      · unfold hazard
        simp only [id_eq, mul_one]
        field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => derivative t)]
    · rw [mul_zero, Real.exp_zero, mul_one]
      ring
    · exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _

theorem inverse_clock (v g e : ℝ) (hRate : 0 < v) (hThreshold : 0 ≤ e)
    (hReach : g < 0 → e < -v / g) :
    0 ≤ inverseClock v g e ∧ cumulativeHazard v g (inverseClock v g e) = e := by
  by_cases hg : g = 0
  · subst g
    simp only [inverseClock, cumulativeHazard, ite_true]
    exact ⟨div_nonneg hThreshold hRate.le, by field_simp⟩
  · let w := 1 + g*e/v
    have hw : 0 < w := by
      by_cases negative : g < 0
      · have h := (lt_div_iff_of_neg negative).mp (hReach negative)
        have : -v < g*e := by linarith [mul_comm g e]
        have h' : -1 < g*e/v := (lt_div_iff₀ hRate).mpr (by linarith)
        dsimp [w]
        linarith
      · have h : 0 ≤ g*e/v := div_nonneg (mul_nonneg (le_of_not_gt negative) hThreshold) hRate.le
        dsimp [w]
        linarith
    have hn : 0 ≤ Real.log w / g := by
      by_cases neg : g < 0
      · have hwOne : w ≤ 1 := by
          dsimp [w]
          linarith [div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg neg.le hThreshold) hRate.le]
        rw [div_eq_mul_inv]
        exact mul_nonneg_of_nonpos_of_nonpos (Real.log_nonpos hw.le hwOne) (inv_nonpos.mpr neg.le)
      · have h : 0 ≤ g*e/v := div_nonneg (mul_nonneg (le_of_not_gt neg) hThreshold) hRate.le
        have hwOne : 1 ≤ w := by dsimp [w]; linarith
        exact div_nonneg (Real.log_nonneg hwOne) (le_of_not_gt neg)
    have cancel : g * (Real.log w / g) = Real.log w := by field_simp
    simp only [inverseClock, cumulativeHazard, hg, ite_false]
    change 0 ≤ Real.log w / g ∧ v * (Real.exp (g * (Real.log w / g)) - 1) / g = e
    refine ⟨hn,?_⟩
    rw [cancel, Real.exp_log hw]
    dsimp [w]
    field_simp
    ring

theorem clock_exhausted (v g e u : ℝ)
    (hRate : 0 < v) (hSlope : g < 0) (_hDelay : 0 ≤ u) (hBeyond : -v / g ≤ e) :
    cumulativeHazard v g u < e := by
  rw [cumulativeHazard, ite_eq_right hSlope.ne]
  apply lt_of_lt_of_le _ hBeyond
  simp only [div_eq_mul_inv]
  apply mul_lt_mul_of_neg_right _ (inv_lt_zero.mpr hSlope)
  linarith [mul_pos hRate (Real.exp_pos (g*u))]

theorem gamma_scale_posterior {I : Type u} [Fintype I]
    (counts : I → ℕ) (exposure : I → ℝ) (α β z : ℝ)
    (_hShape : 0 < α) (_hRate : 0 < β) (hScale : 0 < z)
    (_hExposure : ∀ i, 0 ≤ exposure i) :
    gammaKernel α β z * (∏ i, scaleKernel (counts i) (exposure i) z) =
      gammaKernel (α + ((∑ i, counts i : ℕ) : ℝ)) (β + ∑ i, exposure i) z := by
  simp only [gammaKernel, scaleKernel, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← Real.exp_sum, ← Finset.sum_mul, Finset.sum_neg_distrib]
  have powers : z^(α-1) * z^(∑ i, counts i) =
      z^(α + ((∑ i, counts i : ℕ) : ℝ)-1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hScale]
    congr 1
    ring
  calc
    _ = (z^(α-1) * z^(∑ i, counts i)) *
        (Real.exp (-β*z) * Real.exp (-(∑ i, exposure i)*z)) := by ring
    _ = _ := by rw [powers, ← Real.exp_add]; congr 2; ring

private theorem weighted_min {a b : ℝ} (ha : 0 < a) :
    a * refreshAccept a b = min a b := by
  rw [refreshAccept, mul_min_of_nonneg _ _ ha.le, mul_one]
  congr 1
  field_simp

theorem refresh_balance (qx qy lx ly : ℝ) (hx : 0 < lx) (hy : 0 < ly) :
    qx * lx * qy * refreshAccept lx ly =
      qy * ly * qx * refreshAccept ly lx := by
  calc
    _ = (qx*qy) * (lx * refreshAccept lx ly) := by ring
    _ = (qx*qy) * (ly * refreshAccept ly lx) := by rw [weighted_min hx, weighted_min hy, min_comm]
    _ = _ := by ring

theorem refresh_acceptance_bound (lx ly M : ℝ) (hx : 0 < lx) (hy : 0 ≤ ly)
    (hxM : lx ≤ M) (hyM : ly ≤ M) : ly / M ≤ refreshAccept lx ly := by
  unfold refreshAccept
  apply le_min
  · exact (div_le_one (lt_of_lt_of_le hx hxM)).2 hyM
  · exact div_le_div_of_nonneg_left hy hx hxM

theorem geometric_error (error : ℕ → ℝ) (δ : ℝ) (_hδ : 0 < δ) (hδOne : δ ≤ 1)
    (hStart : error 0 ≤ 1)
    (hStep : ∀ n, error (n + 1) ≤ (1 - δ) * error n) :
    ∀ n, error n ≤ (1 - δ) ^ n := by
  intro n
  induction n with
  | zero => simpa using hStart
  | succ n ih =>
    calc
      _ ≤ (1 - δ) * error n := hStep n
      _ ≤ (1 - δ) * (1 - δ)^n := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hδOne)
      _ = _ := (pow_succ' _ _).symm

end GrowthMigration
