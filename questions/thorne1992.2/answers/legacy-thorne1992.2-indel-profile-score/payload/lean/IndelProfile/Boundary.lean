import IndelProfile.Interior

namespace IndelProfile
open Filter Set
open scoped Topology

/-- The explicit positive lineage marginal reduces to the closed one-row likelihood. -/
theorem lineageSum_eq_oneRow (k : ℕ) (rho b p : ℝ) (ratios : Fin (k + 1) → ℝ)
    (hr : rho ≠ 0) :
    lineageSum k rho b p ratios = oneRow k rho b p (totalContrast k ratios) := by
  dsimp [lineageSum, oneRow, totalContrast]
  rw [pow_add]
  field_simp
  ring

/-- The sole transcendental sign in the correction is a classical strict logarithmic inequality. -/
theorem logRemainder_derivative {u : ℝ} (hu : 0 < u) :
    HasDerivAt logRemainder ((1 - u) ^ 2 / (u * (1 + u) ^ 2)) u := by
  have hu0 : u ≠ 0 := ne_of_gt hu
  have hu1 : 1 + u ≠ 0 := by linarith
  have hi := hasDerivAt_id u
  convert (Real.hasDerivAt_log hu0).add
    (((hi.const_sub 1).const_mul 2).div (hi.const_add 1) hu1) using 1 <;>
    simp [logRemainder] <;> field_simp <;> ring

theorem logRemainder_neg {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    logRemainder u < 0 := by
  have hm : StrictMonoOn logRemainder (Icc u 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc u 1)
    · intro x hx
      exact (logRemainder_derivative (hu0.trans_le hx.1)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := hu0.trans hx.1
      rw [(logRemainder_derivative hx0).deriv]
      exact div_pos (sq_pos_of_ne_zero (by linarith))
        (mul_pos hx0 (sq_pos_of_ne_zero (by linarith)))
  have hh := hm (show u ∈ Icc u 1 from ⟨le_rfl, hu1.le⟩)
    (show (1 : ℝ) ∈ Icc u 1 from ⟨hu1.le, le_rfl⟩) hu1
  simpa [logRemainder] using hh

/-- The exact survival derivative when the indel coordinates change with velocity (1,v). -/
theorem survival_direction_derivative {rho b : ℝ} (hr0 : 0 < rho) (hr1 : rho < 1)
    (hb0 : 0 < b) (hbr : b < rho) (v : ℝ) :
    HasDerivAt (fun z => survival (rho + z) (b + v * z))
      (survival rho b * survivalScore rho b v) 0 := by
  have hb1 : b < 1 := hbr.trans hr1
  have hdn : rho * (1 - b) ≠ 0 := mul_ne_zero (ne_of_gt hr0) (by linarith)
  have hru : rho - b ≠ 0 := by linarith
  have hrn : rho ≠ 0 := ne_of_gt hr0
  have hbn : 1 - b ≠ 0 := by linarith
  have hr1n : 1 - rho ≠ 0 := by linarith
  have hu0 : decay rho b ≠ 0 := ne_of_gt (decay_bounds hr0 hr1 hb0 hbr).1
  have hR : HasDerivAt (fun z : ℝ => rho + z) 1 0 := (hasDerivAt_id 0).const_add rho
  have hB : HasDerivAt (fun z : ℝ => b + v * z) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul v).const_add b
  have hU := (hR.sub hB).div (hR.mul (hB.const_sub 1)) (by simpa using hdn)
  have hLog := hU.log (by simpa [decay] using hu0)
  have hQuot := hLog.div (hR.const_sub 1) (by simpa using hr1n)
  convert hQuot.exp using 1 <;>
    simp [survival, survivalScore, decay] <;>
    field_simp <;> ring

/-- A reusable product-rule bridge, with the exact likelihood rather than an abstract score. -/
theorem oneRow_direction_derivative (k : ℕ) {rho b : ℝ} (hr0 : 0 < rho)
    (hr1 : rho < 1) (hb0 : 0 < b) (hbr : b < rho) (C v : ℝ) :
    HasDerivAt
      (fun z => oneRow k (rho + z) (b + v * z)
        (survival (rho + z) (b + v * z)) C)
      (oneRowScore k rho b (survival rho b) C v (survivalScore rho b v)) 0 := by
  have hR : HasDerivAt (fun z : ℝ => rho + z) 1 0 := (hasDerivAt_id 0).const_add rho
  have hB : HasDerivAt (fun z : ℝ => b + v * z) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul v).const_add b
  have hP := survival_direction_derivative hr0 hr1 hb0 hbr v
  have hPow : HasDerivAt (fun z : ℝ => (b + v * z) ^ k)
      ((k : ℝ) * b ^ k * v / b) 0 := by
    cases k with
    | zero => simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
    | succ k =>
        convert hB.pow (k + 1) using 1 <;> simp [pow_succ] <;>
          field_simp <;> ring
  have hOut := ((hR.const_sub 1).mul (hB.const_sub 1)).mul hPow
  have hIn := (((hR.mul (hB.const_sub 1)).const_mul ((k : ℝ) + 1)).sub
    (hB.const_mul ((k : ℝ) + 1))).add ((hB.pow 2).const_mul ((k : ℝ) + 2))
  have hExtra := (((hR.mul hP).mul (hB.const_sub 1)).const_mul C)
  convert hOut.mul (hIn.add hExtra) using 1 <;>
    simp [oneRow, oneRowScore] <;> ring

/-- Exact correction identity at the historical plug-in ratio. -/
theorem oneRow_score_identity (k : ℕ) {rho b : ℝ} (hr0 : 0 < rho)
    (hr1 : rho < 1) (hb0 : 0 < b) (hbr : b < rho)
    (hcal : rho = calibratedRatio (k + 2)) (p C : ℝ) :
    oneRowScore k rho b p C (correctionB rho b)
        (survivalScore rho b (correctionB rho b)) =
      C * (rho * p * (1 - b) ^ 2 * b ^ k / (1 - rho)) *
        logRemainder (decay rho b) := by
  have hb1 : b < 1 := hbr.trans hr1
  have hD : 0 < 2 * rho - (rho + 1) * b := by
    nlinarith [mul_pos hr0 (sub_pos.mpr hb1)]
  have hrn : rho ≠ 0 := ne_of_gt hr0
  have hbn : b ≠ 0 := ne_of_gt hb0
  have h1b : 1 - b ≠ 0 := by linarith
  have h1r : 1 - rho ≠ 0 := by linarith
  have hrb : rho - b ≠ 0 := by linarith
  have hDn : 2 * rho - (rho + 1) * b ≠ 0 := ne_of_gt hD
  have hu : 0 < decay rho b := (decay_bounds hr0 hr1 hb0 hbr).1
  have hu1 : 1 + decay rho b ≠ 0 := by linarith
  have hk : (k : ℝ) + 4 ≠ 0 := by positivity
  subst rho
  norm_num only [calibratedRatio, Nat.cast_add, Nat.cast_ofNat] at *
  dsimp [oneRowScore, correctionB, survivalScore, logRemainder, decay]
  field_simp
  ring

/-- For every nonzero substitution contrast, the plug-in point has a nonzero
conditional likelihood score in a feasible indel direction. -/
theorem oneRow_score_ne_zero (k : ℕ) {rho b C : ℝ} (hr0 : 0 < rho)
    (hr1 : rho < 1) (hb0 : 0 < b) (hbr : b < rho)
    (hcal : rho = calibratedRatio (k + 2)) (hC : C ≠ 0) :
    oneRowScore k rho b (survival rho b) C (correctionB rho b)
      (survivalScore rho b (correctionB rho b)) ≠ 0 := by
  rw [oneRow_score_identity k hr0 hr1 hb0 hbr hcal]
  have hpos : 0 < rho * survival rho b * (1 - b) ^ 2 * b ^ k / (1 - rho) := by
    have hb1 := hbr.trans hr1
    have hp := survival_pos rho b
    positivity
  have hg : logRemainder (decay rho b) < 0 :=
    logRemainder_neg (decay_bounds hr0 hr1 hb0 hbr).1 (decay_bounds hr0 hr1 hb0 hbr).2
  exact mul_ne_zero (mul_ne_zero hC (ne_of_gt hpos)) (ne_of_lt hg)

/-- The full one-row likelihood cannot have a local maximum at a finite plug-in
fit while a nonzero substitution contrast is held fixed. -/
theorem oneRow_not_local_max (k : ℕ) {rho b C : ℝ} (hr0 : 0 < rho)
    (hr1 : rho < 1) (hb0 : 0 < b) (hbr : b < rho)
    (hcal : rho = calibratedRatio (k + 2)) (hC : C ≠ 0) :
    ¬IsLocalMax
      (fun z => oneRow k (rho + z) (b + correctionB rho b * z)
        (survival (rho + z) (b + correctionB rho b * z)) C) 0 := by
  intro hm
  exact oneRow_score_ne_zero k hr0 hr1 hb0 hbr hcal hC
    (hm.hasDerivAt_eq_zero
      (oneRow_direction_derivative k hr0 hr1 hb0 hbr C (correctionB rho b)))

/-- The conditional correction curve stays in the actual physical indel domain locally. -/
theorem conditionalCurve_eventually_physical {rho b : ℝ} (hr0 : 0 < rho)
    (hr1 : rho < 1) (hb0 : 0 < b) (hbr : b < rho) :
    ∀ᶠ z in 𝓝 (0 : ℝ), conditionalCurve rho b z ∈ indelDomain := by
  have hR : ContinuousAt (fun z : ℝ => rho + z) 0 := by fun_prop
  have hB : ContinuousAt (fun z : ℝ => b + correctionB rho b * z) 0 := by fun_prop
  have h1 := continuousAt_const.eventually_lt hR (by simpa using hr0)
  have h2 := hR.eventually_lt continuousAt_const (by simpa using hr1)
  have h3 := continuousAt_const.eventually_lt hB (by simpa using hb0)
  have h4 := hB.eventually_lt hR (by simpa using hbr)
  filter_upwards [h1, h2, h3, h4] with z h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- Literal physical conditional-ML obstruction, with no unphysical directions allowed. -/
theorem oneRow_not_local_max_on (k : ℕ) {rho b C : ℝ} (hr0 : 0 < rho)
    (hr1 : rho < 1) (hb0 : 0 < b) (hbr : b < rho)
    (hcal : rho = calibratedRatio (k + 2)) (hC : C ≠ 0) :
    ¬IsLocalMaxOn (conditionalLikelihood k C) indelDomain (rho, b) := by
  intro hm
  have hval : conditionalCurve rho b 0 = (rho, b) := by simp [conditionalCurve]
  have ht : Tendsto (conditionalCurve rho b) (𝓝 (0 : ℝ))
      (𝓝[indelDomain] (rho, b)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : ContinuousAt (conditionalCurve rho b) 0 := by
        dsimp [conditionalCurve]
        fun_prop
      simpa only [hval] using hc
    · exact conditionalCurve_eventually_physical hr0 hr1 hb0 hbr
  have hm' : IsMaxFilter (conditionalLikelihood k C)
      (𝓝[indelDomain] (conditionalCurve rho b 0)) (conditionalCurve rho b 0) := by
    simpa only [hval] using hm
  have hc := hm'.comp_of_tendsto (by simpa only [hval] using ht)
  apply oneRow_not_local_max k hr0 hr1 hb0 hbr hcal hC
  simpa [IsLocalMax, conditionalLikelihood, conditionalCurve, Function.comp_def] using hc

/-- Empirical composition does not erase this conditional obstruction. -/
theorem empiricalContrast_formula {m h e : ℝ} (hm : m + 1 ≠ 0) (hh : h + 1 ≠ 0) :
    empiricalContrast m h e = e * (h - m) / (h + 1) := by
  dsimp [empiricalContrast, pooledFrequency]
  field_simp
  ring

theorem empiricalContrast_neg {m h e : ℝ} (hh0 : 0 ≤ h) (hhm : h < m) (he : 0 < e) :
    empiricalContrast m h e < 0 := by
  rw [empiricalContrast_formula (by linarith) (by linarith)]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg he (sub_neg.mpr hhm)) (by linarith)

/-- The witness survival probability is exact, not a decimal approximation. -/
theorem conditional_witness_survival :
    survival (3 / 5) (11 / 35) = (3125 / 7776 : ℝ) := by
  have hu : decay (3 / 5) (11 / 35) = ((5 / 6 : ℝ) ^ 2) := by
    norm_num [decay]
  rw [survival, hu, Real.log_pow]
  rw [show (2 * Real.log (5 / 6 : ℝ)) / (1 - 3 / 5) =
      (5 : ℕ) * Real.log (5 / 6 : ℝ) by norm_num; ring]
  rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  norm_num

/-- A rational finite-rate witness exceeds the infinite-indel-time endpoint. -/
theorem conditional_witness_gap :
    oneRow 1 (3 / 5) (11 / 35) (3125 / 7776) (-1 / 4) -
      (1 - (3 / 5 : ℝ)) ^ 2 * (3 / 5) ^ 3 = 56311 / 13505625 := by
  norm_num [oneRow]

end IndelProfile
