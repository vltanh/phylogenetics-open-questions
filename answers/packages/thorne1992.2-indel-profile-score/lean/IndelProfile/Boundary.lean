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
    (try funext z) <;> simp [logRemainder] <;> field_simp <;> ring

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
      exact div_pos (sq_pos_of_ne_zero (by linarith [hx.2]))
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
    (try funext z) <;> simp [oneRow, oneRowScore] <;> ring <;> simp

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
  have hk : (k : ℝ) = (4 * rho - 2) / (1 - rho) := by
    unfold calibratedRatio at hcal
    push_cast at hcal
    rw [eq_div_iff (by positivity)] at hcal
    rw [eq_div_iff h1r]
    linarith
  have hu' : 1 + decay rho b = (2 * rho - (rho + 1) * b) / (rho * (1 - b)) := by
    unfold decay
    field_simp
    ring
  unfold oneRowScore correctionB survivalScore logRemainder
  rw [hk, hu']
  unfold decay
  generalize hd : 2 * rho - (rho + 1) * b = d at hDn ⊢
  field_simp [hDn]
  rw [← hd]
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
        unfold conditionalCurve
        fun_prop
      simpa only [ContinuousAt, hval] using hc
    · exact conditionalCurve_eventually_physical hr0 hr1 hb0 hbr
  have hm' : IsMaxFilter (conditionalLikelihood k C)
      (𝓝[indelDomain] (conditionalCurve rho b 0)) (conditionalCurve rho b 0) := by
    simpa only [IsLocalMaxOn, hval] using hm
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
  rw [survival, hu, Real.log_pow, Nat.cast_ofNat]
  rw [show (2 * Real.log (5 / 6 : ℝ)) / (1 - 3 / 5) =
      (5 : ℕ) * Real.log (5 / 6 : ℝ) by norm_num; ring]
  rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  norm_num

/-- A rational finite-rate witness exceeds the infinite-indel-time endpoint. -/
theorem conditional_witness_gap :
    oneRow 1 (3 / 5) (11 / 35) (3125 / 7776) (-1 / 4) -
      (1 - (3 / 5 : ℝ)) ^ 2 * (3 / 5) ^ 3 = 56311 / 13505625 := by
  norm_num [oneRow]

theorem singleton_lower {k : ℕ} (hk : 1 ≤ k) :
    (72 : ℝ)^k / 17 ≤ singletonContribution k := by
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (96/100 : ℝ) ^ k ≤
      Real.exp (-((16*(k : ℝ) + (16*k+1)*(16/17)) / 1000)) := by
    calc
      _ ≤ Real.exp (-4/100 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp (-4/100)]) _
      _ ≤ _ := by
        rw [← Real.exp_natCast_mul]
        apply Real.exp_le_exp.mpr
        linarith
  let b : ℝ := (16/17)^16 * (99/100)^16 * (9/5)^14 * (1/4)^2
  have hb : 72 ≤ b * (96/100) := by norm_num [b]
  calc
    _ ≤ (b * (96/100))^k / 17 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hb _) (by norm_num)
    _ = 1/17 * b^k * (96/100)^k := by rw [mul_pow];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by unfold b; positivity)

theorem shift_comparison {ι : Type*} [Fintype ι] (H : Histories ι) (k r : ℕ)
    (h : ℝ) (hp : 0 < h) (hu : h ≤ 1) :
    (h ^ 30 * (16 - 15*h)^2)^k * (1/h)^r *
      (pooledValue H - (32/15 : ℝ)^r) ≤ shiftedValue H k h := by
  have hi : 1 ≤ 1/h := (one_le_div hp).mpr hu
  rw [mul_assoc, shiftedValue]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hr : 0 ≤ (32/15 : ℝ)^r := by positivity
  have hw : ∑ i, H.weight i * (32/15 : ℝ)^r ≤ (32/15 : ℝ)^r := by
    rw [← Finset.sum_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right H.mass hr
  refine le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left hw (pooledValue H)) (by positivity)) ?_
  rw [pooledValue, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hwi := H.nonneg i
  have hgi := H.gain_nonneg i
  rcases le_total r (H.hits i) with hge|hlt
  · calc
      _ ≤ (1/h)^r * (H.weight i * H.gain i) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg hwi hr)) (by positivity)
      _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hi hge) (mul_nonneg hwi hgi)
  · have hg := (H.gain_bound i).trans (pow_le_pow_right₀ (by norm_num) hlt)
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (mul_le_mul_of_nonneg_left hg hwi))) (by positivity)

/-- A single informative draw suffices to improve a bounded background.
All-zero hit terms have total contribution at most one. -/
theorem shift_first {ι : Type*} [Fintype ι] (H : Histories ι) (k : ℕ)
    (h : ℝ) (hp : 0 < h) (hu : h ≤ 1) :
    (h ^ 30 * (16 - 15*h)^2)^k * (1/h) *
      (pooledValue H - (1-h)) ≤ shiftedValue H k h := by
  have hi : 1 ≤ 1/h := (one_le_div hp).mpr hu
  rw [mul_assoc, shiftedValue]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hw : ∑ i, H.weight i * (1-h) ≤ 1-h := by
    rw [← Finset.sum_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right H.mass (sub_nonneg.mpr hu)
  refine le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left hw (pooledValue H)) (by positivity)) ?_
  rw [pooledValue, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hw := H.nonneg i
  have hg := H.gain_nonneg i
  by_cases he : H.hits i = 0
  · have hh := H.gain_bound i
    rw [he,pow_zero] at hh
    rw [he,pow_zero,mul_one]
    field_simp
    nlinarith [mul_nonneg hw (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hh))]
  · calc
      _ ≤ (1/h) * (H.weight i * H.gain i) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg hw (sub_nonneg.mpr hu))) (by positivity)
      _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (le_self_pow₀ hi he) (mul_nonneg hw hg)

private lemma shift_sup {ι Θ : Type*} [Fintype ι] (H : Θ → Histories ι)
    (P U a b : ℝ) (ha : 0 < a)
    (hP : IsLUB (Set.range (fun t => pooledValue (H t))) P)
    (h : ∀ t, a * (pooledValue (H t) - b) ≤ U) :
    a * (P - b) ≤ U := by
  rw [mul_comm, ← le_div_iff₀ ha, sub_le_iff_le_add]
  apply hP.2
  rintro _ ⟨t,rfl⟩
  rw [← sub_le_iff_le_add, le_div_iff₀ ha, mul_comm]
  exact h t

theorem finite_profile_loss {ι Θ : Type*} [Fintype ι] (H : Θ → Histories ι)
    (P U : ℝ) (w : Θ)
    (hP : IsLUB (Set.range (fun t => pooledValue (H t))) P)
    (hw : singletonContribution 1 ≤ pooledValue (H w))
    (hU : ∀ t, shiftedValue (H t) 1 (499/500) ≤ U) :
    4 < P ∧ (2001/2000) * P ≤ U := by
  have hp := (singleton_lower (k := 1) (by norm_num)).trans (hw.trans (hP.1 ⟨w,rfl⟩))
  have hp4 : 4 < P := by linarith
  refine ⟨hp4, ?_⟩
  let h : ℝ := 499/500
  have hh := shift_sup H P U ((h^30 * (16-15*h)^2)^1 * (1/h)) (1-h)
    (by unfold h; norm_num) hP
    (fun t => (shift_first (H t) 1 h (by norm_num [h]) (by norm_num [h])).trans (hU t))
  unfold h at hh
  norm_num at hh
  linarith

theorem exponential_profile_loss {ι Θ : Type*} [Fintype ι] (H : Θ → Histories ι)
    (k : ℕ) (hk : 6 ≤ k) (P U : ℝ) (w : Θ)
    (hP : IsLUB (Set.range (fun t => pooledValue (H t))) P)
    (hw : singletonContribution k ≤ pooledValue (H w))
    (hU : ∀ t, shiftedValue (H t) k (99/100) ≤ U) :
    0 < P ∧ (101/100)^k * P ≤ U := by
  have hp := (singleton_lower (k := k) (by omega)).trans (hw.trans (hP.1 ⟨w,rfl⟩))
  have hp0 : 0 < P := lt_of_lt_of_le (by positivity) hp
  have he : (32/15 : ℝ)^(4*k) ≤ P / 40 := by
    rw [pow_mul]
    have hpow : (3 : ℝ)^6 ≤ 3^k := pow_le_pow_right₀ (by norm_num) hk
    have hstep : ((32/15 : ℝ)^4)^k * (3:ℝ)^k ≤ 72^k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hcomp := mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ ((32/15 : ℝ)^4)^k by positivity)
    linarith
  let h : ℝ := 99/100
  let c : ℝ := h^30 * (16-15*h)^2
  have hh := shift_sup H P U (c^k * (1/h)^(4*k)) ((32/15)^ (4*k))
    (by unfold c h; positivity) hP
    (fun t => (shift_comparison (H t) k (4*k) h (by norm_num [h]) (by norm_num [h])).trans (hU t))
  rw [pow_mul, ← mul_pow] at hh
  have h1 : (101/100 : ℝ)^k * (1007/1000)^k ≤ (c*(1/h)^4)^k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num [c,h]) _
  have h2 : (40/39 : ℝ) ≤ (1007/1000)^k :=
    le_trans (show (40/39 : ℝ) ≤ (1007/1000)^6 by norm_num)
      (pow_le_pow_right₀ (by norm_num) hk)
  refine ⟨hp0, le_trans ?_ hh⟩
  calc
    _ = (101/100 : ℝ)^k * (40/39) * (39/40 * P) := by ring
    _ ≤ (c * (1/h)^4)^k * (39/40 * P) :=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans h1)
        (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by unfold c h; positivity)

theorem counts_shifted {ι : Type*} [Fintype ι] (F : F84Counts ι) (k : ℕ) (h : ℝ) :
    countValue F k h = shiftedValue F.history k h := by
  unfold countValue shiftedValue
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [F84Counts.history, pow_add, div_eq_mul_inv]
  ring

theorem counts_pooled {ι : Type*} [Fintype ι] (F : F84Counts ι) (k : ℕ) :
    countValue F k 1 = pooledValue F.history := by
  rw [counts_shifted]
  norm_num [shiftedValue,pooledValue]

theorem no_change_identity (k : ℕ) :
    noChangeTerm k (16/17) (1/100) (1/1000) (3/4) (15/16) =
      singletonContribution k := by
  unfold noChangeTerm singletonContribution
  rw [pow_mul,pow_mul,pow_mul,pow_mul,mul_pow,mul_pow,mul_pow]
  norm_num
  ring_nf

/-- Free optimization contains the shifted-composition fits. The constrained
value uses the fragment ratio at the pooled composition. -/
theorem fragment_profile_gap {ι Θ : Type*} [Fintype ι]
    (F : Θ → F84Counts ι) (rho r : Θ → ℝ) (k : ℕ) (P D U : ℝ) (w : Θ)
    (hP : IsLUB (Set.range (fun t => countValue (F t) k 1)) P)
    (hD : IsLUB ((fun t => countValue (F t) k 1) ''
      {t | rho t = fragmentRatio k (r t)}) D)
    (hw : noChangeTerm k (16/17) (1/100) (1/1000) (3/4) (15/16) ≤
      countValue (F w) k 1)
    (hU : ∀ t h, 0 < h → h ≤ 1 → countValue (F t) k h ≤ U) :
    D ≤ P ∧ (k = 1 → 4 < P ∧ (2001/2000) * P ≤ U) ∧
      (6 ≤ k → 0 < P ∧ (101/100)^k * P ≤ U) := by
  have hd : D ≤ P := by
    apply hD.2
    rintro _ ⟨t, _, rfl⟩
    exact hP.1 ⟨t,rfl⟩
  simp only [counts_pooled] at hP
  rw [no_change_identity, counts_pooled] at hw
  simp only [counts_shifted] at hU
  refine ⟨hd,?_,?_⟩
  · rintro rfl
    exact finite_profile_loss (fun t => (F t).history) P U w hP hw
      (fun t => hU t _ (by norm_num) (by norm_num))
  · intro hk
    exact exponential_profile_loss (fun t => (F t).history) k hk P U w hP hw
      (fun t => hU t _ (by norm_num) (by norm_num))

theorem site_expansion {ι : Type*} [Fintype ι] {k : ℕ} {t : RatePoint}
    (A : Pairings ι k t) (h : ℝ) :
    siteValue A h = countValue (siteCounts A) k h := by
  unfold siteValue countValue
  rw [Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.prod_add, Finset.powerset_univ, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  simp only [siteCounts, termWeight, Finset.prod_mul_distrib, Finset.prod_const, pow_zero]
  ring

theorem site_lower {ι : Type*} [Fintype ι] {k : ℕ} {t : RatePoint}
    (A : Pairings ι k t) :
    noChangeTerm k t.rho t.r t.time t.g t.w ≤ siteValue A 1 := by
  unfold siteValue
  simp only [one_pow, mul_one, one_mul, div_one, show (16:ℝ)-15 = 1 by norm_num]
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => A.weight i *
    ∏ j, (informativePart t (A.kind i j) * (32/15) + independentPart t (A.kind i j)))
    (fun i _ => mul_nonneg (A.nonneg i) (Finset.prod_nonneg fun j _ =>
      add_nonneg (mul_nonneg (column_bounds t _).1 (by norm_num))
        (column_bounds t _).2.1)) (Finset.mem_univ A.single))
  rw [A.probability, Fintype.prod_sum_type]
  simp only [A.matching, A.crossing, informativePart, independentPart,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have he : (t.g*(1-t.w)/2 + t.g*t.w)*(32/15) + (1-t.g) =
      (1-t.g) + t.g*(1-t.w)*(16/15) + t.g*t.w*(32/15) := by ring
  rw [he, zero_mul, zero_add]
  unfold noChangeTerm singletonMass
  exact le_of_eq (by ring)

theorem site_profile_gap {ι : Type*} [Fintype ι] (k : ℕ)
    (A : ∀ t : RatePoint, Pairings ι k t) (P D U : ℝ)
    (hP : IsLUB (Set.range (fun t => siteValue (A t) 1)) P)
    (hD : IsLUB ((fun t => siteValue (A t) 1) ''
      {t | t.rho = fragmentRatio k t.r}) D)
    (hU : ∀ t h, 0 < h → h ≤ 1 → siteValue (A t) h ≤ U) :
    D ≤ P ∧ (k = 1 → 4 < P ∧ (2001/2000) * P ≤ U) ∧
      (6 ≤ k → 0 < P ∧ (101/100)^k * P ≤ U) := by
  simp only [site_expansion] at hP hD hU
  apply fragment_profile_gap (fun t => siteCounts (A t)) RatePoint.rho RatePoint.r
    k P D U examplePoint hP hD _ hU
  rw [← site_expansion]
  exact site_lower (A examplePoint)

end IndelProfile
