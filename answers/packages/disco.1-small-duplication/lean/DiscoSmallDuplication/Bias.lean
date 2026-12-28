module
public import DiscoSmallDuplication.BiasDefs

@[expose] public noncomputable section

namespace DiscoSmallDuplication

theorem pair_weight_identity (a b r p₁ p₂ : ℝ) :
    pairWeight a b r p₁ p₁ + pairWeight a b r p₂ p₂ - 2*pairWeight a b r p₁ p₂ =
      (a-2*b)*(p₁-p₂)^2 := by
  unfold pairWeight
  ring

theorem reversed_pair_weight_identity (a b r p₁ p₂ : ℝ) :
    2*pairWeight a b r p₁ p₂ - pairWeight a b r p₁ p₁ - pairWeight a b r p₂ p₂ =
      (2*b-a)*(p₁-p₂)^2 := by
  unfold pairWeight
  ring

/-- Oracle, internal-edge minimization and all-edge minimization.
The last comparison favors the opposite pairing. -/
theorem bias_coefficients :
    ((452-420 : ℝ)/2700 - 2*0 = 8/675) ∧
    ((492-840 : ℝ)/2700 - 2*((36-60)/180) = 31/225) ∧
    ((588-864 : ℝ)/2700 - 2*((60-60)/180) = -(23/225)) ∧
    (8/675 : ℝ) ≤ 31/225 ∧ (8/675 : ℝ) ≤ 23/225 := by
  norm_num

private lemma exp_integral (a : ℝ) (ha : a ≠ 0) :
    (∫ x in (0 : ℝ)..1, Real.exp (a*x)) = (Real.exp a - 1) / a := by
  have h := intervalIntegral.mul_integral_comp_mul_left
    (f := Real.exp) (a := (0 : ℝ)) (b := 1) (c := a)
  rw [mul_zero, mul_one, integral_exp, Real.exp_zero] at h
  exact (eq_div_iff ha).2 (by simp [mul_comm, h])

private lemma shifted_integral_gap (d : ℝ) (hd : 0 ≤ d) :
     (1 : ℝ)/8 < (∫ x in (0 : ℝ)..1, Real.exp ((d-1)*x)) -
      (∫ x in (0 : ℝ)..1, Real.exp ((d-2)*x)) := by
  have integrable (a : ℝ) : IntervalIntegrable (fun x => Real.exp (a*x))
      MeasureTheory.volume 0 1 := by
    exact (by fun_prop : Continuous (fun x => Real.exp (a*x))).intervalIntegrable 0 1
  have base : (∫ x in (0 : ℝ)..1, Real.exp (-x) - Real.exp (-2*x)) =
      (1 - Real.exp (-1))^2 / 2 := by
    have eq : (∫ x in (0 : ℝ)..1, Real.exp (-x) - Real.exp (-2*x)) =
        ∫ x in (0 : ℝ)..1, Real.exp ((-1)*x) - Real.exp (-2*x) := by
      simp only [neg_mul, one_mul]
    rw [eq, intervalIntegral.integral_sub (integrable _) (integrable _),
      exp_integral (-1) (by norm_num), exp_integral (-2) (by norm_num)]
    rw [show Real.exp (-2) = Real.exp (-1) * Real.exp (-1) by
      rw [← Real.exp_add]; congr 1; norm_num]
    ring
  have he : Real.exp (-1) < 1/2 := by
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_lt_one_div_of_lt
      (by norm_num : 0 < (2 : ℝ)) Real.exp_one_gt_two
  have hbase : (1 : ℝ)/8 < (∫ x in (0 : ℝ)..1, Real.exp (-x) - Real.exp (-2*x)) := by
    rw [base]
    have h := pow_lt_pow_left₀ (show (1 : ℝ)/2 < 1 - Real.exp (-1) by linarith)
      (by norm_num) (show (2 : ℕ) ≠ 0 by decide)
    linarith
  apply hbase.trans_le
  rw [← intervalIntegral.integral_sub (integrable (d-1)) (integrable (d-2))]
  apply intervalIntegral.integral_mono_on (by norm_num)
  · exact (by fun_prop : Continuous (fun x : ℝ => Real.exp (-x) - Real.exp (-2*x))).intervalIntegrable 0 1
  · exact (integrable (d-1)).sub (integrable (d-2))
  · intro x hx
    have hdiff : 0 ≤ Real.exp (-x) - Real.exp (-2*x) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [hx.1]))
    have hexp := Real.one_le_exp (mul_nonneg hd hx.1)
    rw [show (d-1)*x = d*x + (-x) by ring,
      show (d-2)*x = d*x + (-2*x) by ring, Real.exp_add, Real.exp_add, ← mul_sub]
    exact le_mul_of_one_le_left hdiff hexp

theorem reference_lower (d k : ℝ) (positive : 0 < d) (small : d ≤ 1/10^7)
    (hk : 8/675 ≤ k) :
    d^2 / 10800 < referenceGap d k := by
  let gap := (∫ x in (0 : ℝ)..1, Real.exp ((d-1)*x)) -
    (∫ x in (0 : ℝ)..1, Real.exp ((d-2)*x))
  have hgap : 1/8 < gap := shifted_integral_gap d positive.le
  have hsq : 1/64 < gap^2 := by
    have h := pow_lt_pow_left₀ hgap (by norm_num : (0 : ℝ) ≤ 1/8) (by decide : 2 ≠ 0)
    norm_num at h ⊢
    exact h
  have hexp : 1/2 < Real.exp (-6*d) := by
    linarith only [Real.add_one_le_exp (-6*d), small]
  have hprod : 1/128 < gap^2 * Real.exp (-6*d) := by
    calc
      (1 : ℝ)/128 = (1/64)*(1/2) := by norm_num
      _ < gap^2 * Real.exp (-6*d) :=
        mul_lt_mul'' hsq hexp (by norm_num) (by norm_num)
  have hfactor : Real.exp (-2*d)^3 = Real.exp (-6*d) := by
    rw [pow_succ, pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hexact : referenceGap d k = k * d^2 * (gap^2 * Real.exp (-6*d)) := by
    unfold referenceGap separation
    rw [← mul_sub, ← hfactor]
    change k * Real.exp (-2*d) * (d * Real.exp (-2*d) * gap)^2 = _
    ring
  rw [hexact]
  have hp := mul_lt_mul_of_pos_left hprod
    (show 0 < (8/675 : ℝ) * d^2 by positivity)
  have hk' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (sq_nonneg d))
    (show 0 ≤ gap^2 * Real.exp (-6*d) by positivity)
  linarith only [hp, hk']

theorem positive_loss_gap (d k pI resolved pure withLoss : ℝ)
    (positive : 0 < d) (small : d ≤ 1/10^7) (hk : 8/675 ≤ k)
    (mass : pI = Real.exp (-2*d*d^3))
    (conditional : referenceGap d k - 120*d^3 - 121*d^3 ≤ resolved)
    (birth : pI * resolved - 22*d^4 ≤ pure)
    (loss : pure - 8192*d^4 ≤ withLoss) :
    d^2 / 30000 < withLoss := by
  have h3 : d^3 ≤ d^2 / 10^7 := by
    calc
      d^3 = d^2 * d := by ring
      _ ≤ d^2 * (1/10^7) := mul_le_mul_of_nonneg_left small (sq_nonneg d)
      _ = _ := by ring
  have h4 : d^4 ≤ d^2 / 10^14 := by
    calc
      d^4 = d^3 * d := by ring
      _ ≤ (d^2 / 10^7) * (1/10^7) :=
        mul_le_mul h3 small positive.le (by positivity)
      _ = _ := by ring
  have hcond : (1/10800 - 241/10^7) * d^2 < resolved := by
    linarith only [reference_lower d k positive small hk, conditional, h3]
  have hpos : 0 ≤ resolved := by
    have hp : 0 ≤ (1/10800 - 241/10^7 : ℝ) * d^2 :=
      mul_nonneg (by norm_num) (sq_nonneg d)
    exact hp.trans hcond.le
  have hmass : 1/2 ≤ pI := by
    rw [mass]
    have he := Real.add_one_le_exp (-2*d*d^3)
    linarith only [he, h4, show d^2 ≤ 1 from
      calc
        d^2 ≤ (1/10^7 : ℝ)^2 := pow_le_pow_left₀ positive.le small 2
        _ ≤ 1 := by norm_num]
  have hweighted := mul_le_mul_of_nonneg_right hmass hpos
  have margin : (0 : ℝ) < (1/2)*(1/10800 - 241/10^7) - 8214/10^14 - 1/30000 := by
    norm_num
  have hmargin := mul_pos margin (sq_pos_of_pos positive)
  linarith only [hweighted, hcond, h4, birth, loss, hmargin]

end DiscoSmallDuplication
