module

public import ExclusionQuartets.Defs
import all ExclusionQuartets.Defs

set_option autoImplicit false

public noncomputable section

namespace ExclusionQuartetsChallenge

open ExclusionQuartets

open Filter
open scoped Interval

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem six_lineage_counts :
    twoTwoHistories.length = 2700 ∧
    twoTwoScore (some Split.ab_cd) = 236 ∧
    twoTwoScore (some Split.ac_bd) = 206 ∧
    twoTwoScore (some Split.ad_bc) = 206 ∧
    twoTwoScore none = 2052 := by
  decide +kernel

theorem fixed_tuple_grouping_excess :
    (twoTwoScore (some Split.ab_cd) : ℚ) / twoTwoHistories.length -
      (twoTwoScore (some Split.ac_bd) : ℚ) / twoTwoHistories.length = 1/90 := by
  obtain ⟨hlen, htrue, halt, _, _⟩ := six_lineage_counts
  rw [hlen, htrue, halt]
  norm_num

private theorem exp_integral (a : ℝ) (ha : a ≠ 0) :
    (∫ x in (0 : ℝ)..1, Real.exp (a*x)) = (Real.exp a - 1) / a := by
  have h := intervalIntegral.mul_integral_comp_mul_left
    (f := Real.exp) (a := (0 : ℝ)) (b := 1) (c := a)
  rw [mul_zero, mul_one, integral_exp, Real.exp_zero] at h
  exact (eq_div_iff ha).2 (by simp [mul_comm, h])

private theorem shifted_integral_gap (d : ℝ) (hd : 0 ≤ d) :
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

theorem reference_lower_bound (d : ℝ) (positive : 0 < d) (small : d ≤ 1/10^7) :
    d^2 / 2880 < starContrast d := by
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
  have hexact : starContrast d = (2/45) * d^2 * (gap^2 * Real.exp (-6*d)) := by
    unfold starContrast separation
    rw [← mul_sub, ← hfactor]
    change (2/45) * Real.exp (-2*d) * (d * Real.exp (-2*d) * gap)^2 = _
    ring
  rw [hexact]
  have hp := mul_lt_mul_of_pos_left hprod
    (show 0 < (2/45 : ℝ) * d^2 by positivity)
  linarith only [hp]

theorem positive_loss_expected_gap (d : ℝ) (positive : 0 < d) (small : d ≤ 1/10^7)
    (m : CoupledMeans d (d^3) (d^4)) :
    d^2 / 10^4 < m.withLossResolved := by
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
  have hcond : (1/2880 - 241/10^7) * d^2 < m.conditionalResolved := by
    linarith only [reference_lower_bound d positive small, m.conditionalBound,
      m.truncatedFormula, h3]
  have hpos : 0 ≤ m.conditionalResolved := by
    have hp : 0 ≤ (1/2880 - 241/10^7 : ℝ) * d^2 :=
      mul_nonneg (by norm_num) (sq_nonneg d)
    exact hp.trans hcond.le
  have hmass : 1/2 ≤ m.noInternalBirth := by
    rw [m.noBirthMass]
    have he := Real.add_one_le_exp (-2*d*d^3)
    linarith only [he, h4, show d^2 ≤ 1 from
      calc
        d^2 ≤ (1/10^7 : ℝ)^2 := pow_le_pow_left₀ positive.le small 2
        _ ≤ 1 := by norm_num]
  have hweighted := mul_le_mul_of_nonneg_right hmass hpos
  have hinner : m.noInternalBirth * m.conditionalResolved - 22*d^4 ≤ m.pureBirthResolved := by
    convert m.internalBirthBound using 1
    ring
  have margin : (0 : ℝ) < (1/2)*(1/2880 - 241/10^7) - 8214/10^14 - 1/10^4 := by
    norm_num
  have hmargin := mul_pos margin (sq_pos_of_pos positive)
  linarith only [hweighted, hcond, h4, hinner, m.lossBound, hmargin]

theorem eventual_discordant_preference (scoreGap : ℕ → ℝ) (g : ℝ) (positive : 0 < g)
    (converges : Filter.Tendsto scoreGap Filter.atTop (nhds g)) :
    ∀ᶠ n in Filter.atTop, 0 < scoreGap n := by
  exact (tendsto_order.mp converges).1 0 positive


end ExclusionQuartetsChallenge
