module
public import DiscoSmallDuplication.CommonDefs

@[expose] public noncomputable section

namespace DiscoSmallDuplication

theorem pair_cross_identity (a b r pA pB pC pD : ℝ) :
    pairWeight a b r pA pC + pairWeight a b r pB pD -
      pairWeight a b r pA pB - pairWeight a b r pC pD =
      (a-2*b)*(pA-pD)*(pC-pB) := by
  unfold pairWeight
  ring

theorem reversed_pair_cross_identity (a b r pA pB pC pD : ℝ) :
    pairWeight a b r pA pD + pairWeight a b r pB pC -
      pairWeight a b r pA pB - pairWeight a b r pC pD =
      (2*b-a)*(pA-pC)*(pB-pD) := by
  unfold pairWeight
  ring

theorem common_coefficients :
    ((508-848 : ℝ)/2700 - 2*((44-60)/180) = 7/135) ∧
    ((1604-2552 : ℝ)/8100 - 2*((140-180)/540) = 7/225) ∧
    (8/675 : ℝ) ≤ 7/135 ∧ (8/675 : ℝ) ≤ 7/225 := by
  norm_num

private lemma baseline_integral (a : ℝ) (ha : 0 < a) :
    (∫ x in (0 : ℝ)..1, Real.exp (-a*x)) = (1 - Real.exp (-a)) / a := by
  have h := intervalIntegral.mul_integral_comp_mul_left
    (f := Real.exp) (a := (0 : ℝ)) (b := 1) (c := -a)
  rw [mul_zero, mul_one, integral_exp, Real.exp_zero] at h
  apply (eq_div_iff ha.ne').mpr
  linarith only [h]

private lemma separation_diff (d a b : ℝ) (hd : 0 < d) (hab : a ≤ b)
    (base : 1/8 < (∫ x in (0 : ℝ)..1, Real.exp (-a*x)) -
      (∫ x in (0 : ℝ)..1, Real.exp (-b*x))) :
    d*Real.exp (-2*d)/8 < separation d a - separation d b := by
  have integrable (c : ℝ) : IntervalIntegrable (fun x => Real.exp (c*x))
      MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous (fun x => Real.exp (c*x))).intervalIntegrable 0 1
  unfold separation
  rw [← mul_sub, div_eq_mul_one_div]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  apply base.trans_le
  rw [← intervalIntegral.integral_sub (integrable (-a)) (integrable (-b)),
    ← intervalIntegral.integral_sub (integrable (d-a)) (integrable (d-b))]
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((integrable (-a)).sub (integrable (-b))) ((integrable (d-a)).sub (integrable (d-b)))
  intro x hx
  have hdif : 0 ≤ Real.exp (-a*x) - Real.exp (-b*x) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hab) hx.1))
  rw [show (d-a)*x = d*x + (-a*x) by ring, show (d-b)*x = d*x + (-b*x) by ring,
    Real.exp_add, Real.exp_add, ← mul_sub]
  exact le_mul_of_one_le_left hdif (Real.one_le_exp (mul_nonneg hd.le hx.1))

private lemma common_differences (d : ℝ) (hd : 0 < d) :
    let t := d*Real.exp (-2*d)/8
    t < separation d (1/10) - separation d 20 ∧
    t < separation d 1 - separation d 4 ∧
    t < separation d (1/10) - separation d 1 ∧
    t < separation d 4 - separation d 20 := by
  have hA : 9/10 ≤ ∫ x in (0 : ℝ)..1, Real.exp (-(1/10)*x) := by
    calc
      (9:ℝ)/10 = ∫ _x in (0 : ℝ)..1, (9:ℝ)/10 := by
        rw [intervalIntegral.integral_const]
        norm_num
      _ ≤ _ := by
        apply intervalIntegral.integral_mono_on (by norm_num)
          (by exact continuous_const.intervalIntegrable 0 1)
          ((by fun_prop : Continuous (fun x : ℝ => Real.exp (-(1/10)*x))).intervalIntegrable 0 1)
        intro x hx
        exact le_trans (by linarith only [hx.2]) (Real.add_one_le_exp _)
  have hC : (1:ℝ)/2 < (∫ x in (0 : ℝ)..1, Real.exp (-1*x)) ∧
      (∫ x in (0 : ℝ)..1, Real.exp (-1*x)) < 2/3 := by
    rw [baseline_integral 1 (by norm_num), Real.exp_neg, ← one_div]
    constructor <;> linarith only [
      one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 2) Real.exp_one_gt_two,
      one_div_lt_one_div_of_lt (Real.exp_pos _) Real.exp_one_lt_three]
  have hB : (3:ℝ)/16 < (∫ x in (0 : ℝ)..1, Real.exp (-4*x)) ∧
      (∫ x in (0 : ℝ)..1, Real.exp (-4*x)) < 1/4 := by
    rw [baseline_integral 4 (by norm_num)]
    constructor
    · rw [Real.exp_neg, ← one_div]
      have hl : 4 < Real.exp 4 := by linarith only [Real.add_one_le_exp 4]
      linarith only [one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 4) hl]
    · linarith only [Real.exp_pos (-4)]
  have hD : (∫ x in (0 : ℝ)..1, Real.exp (-20*x)) < 1/20 := by
    rw [baseline_integral 20 (by norm_num)]
    linarith only [Real.exp_pos (-20)]
  exact ⟨separation_diff d _ _ hd (by norm_num) (by linarith only [hA,hD]),
    separation_diff d _ _ hd (by norm_num) (by linarith only [hC.1,hB.2]),
    separation_diff d _ _ hd (by norm_num) (by linarith only [hA,hC.2]),
    separation_diff d _ _ hd (by norm_num) (by linarith only [hB.1,hD])⟩

theorem common_lower (d k : ℝ) (reverse : Bool) (positive : 0 < d) (small : d ≤ 1/10^7)
    (hk : 8/675 ≤ k) : d^2 / 10800 < commonGap d k reverse := by
  have hexp : 1/2 < Real.exp (-6*d) := by
    linarith only [Real.add_one_le_exp (-6*d), small]
  have hfactor : Real.exp (-2*d)^3 = Real.exp (-6*d) := by
    rw [pow_succ, pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  let t := d*Real.exp (-2*d)/8
  have ht : 0 < t := by unfold t; positivity
  have step (x y : ℝ) (hx : t < x) (hy : t < y) :
      d^2/10800 < k * Real.exp (-2*d) * (x*y) := by
    have kp : 0 < k := by linarith only [hk]
    calc
      _ = (8/675) * d^2/64 * (1/2) := by ring
      _ < (8/675) * d^2/64 * Real.exp (-6*d) :=
        mul_lt_mul_of_pos_left hexp (by positivity)
      _ = (8/675) * Real.exp (-2*d) * (t*t) := by
        rw [← hfactor]
        unfold t
        ring
      _ ≤ k * Real.exp (-2*d) * (t*t) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le)
          (mul_nonneg ht.le ht.le)
      _ < _ := mul_lt_mul_of_pos_left (mul_lt_mul'' hx hy ht.le ht.le) (by positivity)
  obtain ⟨hAD, hCB, hAC, hBD⟩ := common_differences d positive
  cases reverse
  · exact step _ _ hAD hCB
  · exact step _ _ hAC hBD

theorem common_loss_gap (d k pI resolved pure withLoss : ℝ) (reverse : Bool)
    (positive : 0 < d) (small : d ≤ 1/10^7) (hk : 8/675 ≤ k)
    (mass : pI = Real.exp (-2*d*d^3))
    (conditional : commonGap d k reverse - 120*d^3 - 121*d^3 ≤ resolved)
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
    linarith only [common_lower d k reverse positive small hk, conditional, h3]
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
