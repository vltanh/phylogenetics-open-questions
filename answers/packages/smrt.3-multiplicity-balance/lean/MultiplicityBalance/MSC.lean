import MultiplicityBalance.Weights
import MultiplicityBalance.Integration

set_option autoImplicit false

namespace MultiplicityBalance

open scoped BigOperators

/-- The exponential waiting-time integration is performed, not assumed as
an abstract marginal identity. Exp(1) has density exp(-w) on w > 0. -/
theorem coalescent_correlation_integral (h t : ℝ) (hh : 0 ≤ h) :
    (∫ w : ℝ in Set.Ioi 0, Real.exp (-h * (t + w)) * Real.exp (-w)) =
      Real.exp (-h * t) / (1 + h) := by
  have hf : (fun w : ℝ => Real.exp (-h * (t + w)) * Real.exp (-w)) =
      (fun w => Real.exp (-h * t) * Real.exp (-(1 + h) * w)) := by
    funext w
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hf, MeasureTheory.integral_const_mul,
    integral_exp_mul_Ioi (by linarith : -(1 + h) < 0) 0]
  simp only [mul_zero, Real.exp_zero, div_eq_mul_inv, inv_neg, mul_neg, neg_mul, one_mul, neg_neg]

theorem terminal_age_positive : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem base_physical (b : Bool) :
    mscMismatch (rate b) (Real.log 2) = baseMismatch b := by
  have he : Real.exp (-Real.log 2) = (1 / 2 : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have he2 : Real.exp (-(2 * Real.log 2)) = (1 / 4 : ℝ) := by
    rw [show -(2 * Real.log 2) = -Real.log 2 + -Real.log 2 by ring, Real.exp_add, he]
    norm_num
  cases b <;> norm_num [mscMismatch, rate, baseMismatch, he, he2]

theorem base_correlation_physical (b : Bool) :
    Real.exp (-rate b * Real.log 2) / (1 + rate b) = baseCorrelation b := by
  have h := base_physical b
  have hc : 1 - 2 * baseMismatch b = baseCorrelation b := by
    cases b <;> norm_num [baseMismatch, baseCorrelation]
  unfold mscMismatch at h
  rw [← hc]
  linarith

theorem cross_physical (b : Bool) (f : ℝ) :
    mscMismatch (rate b) (Real.log 2 + f) = crossMismatch b f := by
  unfold mscMismatch crossMismatch
  rw [show -rate b * (Real.log 2 + f) =
      -rate b * Real.log 2 + -rate b * f by ring, Real.exp_add]
  have hc := base_correlation_physical b
  have hb : (1 - baseCorrelation b) / 2 = baseMismatch b := by
    cases b <;> norm_num [baseCorrelation, baseMismatch]
  rw [show Real.exp (-rate b * Real.log 2) * Real.exp (-rate b * f) /
      (1 + rate b) =
      (Real.exp (-rate b * Real.log 2) / (1 + rate b)) * Real.exp (-rate b * f) by ring]
  rw [hc, ← hb]
  ring

theorem cross_gap_positive (b : Bool) {f : ℝ} (hf : 0 < f) :
    baseMismatch b < crossMismatch b f := by
  have hr : 0 < rate b := by cases b <;> norm_num [rate]
  have hc : 0 < baseCorrelation b / 2 := by cases b <;> norm_num [baseCorrelation]
  have he : Real.exp (-rate b * f) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith)
  unfold crossMismatch
  have hp := mul_pos hc (sub_pos.mpr he)
  linarith

theorem msc_mismatch_strictMono {h : ℝ} (hh : 0 < h) : StrictMono (mscMismatch h) := by
  intro t u htu
  have he : Real.exp (-h * u) < Real.exp (-h * t) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have hd := div_lt_div_of_pos_right he (by linarith : 0 < 1 + h)
  unfold mscMismatch
  linarith

/-- A uniform bound for BOTH rates, retaining their actual correlation factors. -/
theorem cross_increment_bound (b : Bool) {f : ℝ} (hf : 0 ≤ f) :
    crossMismatch b f - baseMismatch b ≤ f / 8 := by
  have he := Real.add_one_le_exp (-rate b * f)
  cases b <;> norm_num [rate, crossMismatch, baseCorrelation] at he ⊢ <;> linarith

variable {L : Type*} [Fintype L]

theorem common_weight_repair (p : Weights L) (h : L → ℝ)
    (hh : ∀ l, 0 < h l) (t f : ℝ) (hf : 0 < f) :
    mean p (fun l => mscMismatch (h l) t) <
      mean p (fun l => mscMismatch (h l) (t + f)) := by
  exact mean_strict p (fun l => msc_mismatch_strictMono (hh l) (by linarith))

theorem chosen_baseline_bias (p q : Weights L) :
    mean p (fun l => baseMismatch (rateChoice p q l)) -
      mean q (fun l => baseMismatch (rateChoice p q l)) = imbalance p q / 12 := by
  have he : (fun l => baseMismatch (rateChoice p q l)) =
      extremalLevel p q (3 / 8) (11 / 24) := by
    funext l
    by_cases h : q.value l < p.value l <;>
      simp [baseMismatch, rateChoice, extremalLevel, h]
  rw [he, extremal_bias]
  ring

theorem chosen_reversal_bound (p q : Weights L) {f : ℝ} (hf : 0 ≤ f) :
    imbalance p q / 12 - f / 8 ≤
      mean p (fun l => baseMismatch (rateChoice p q l)) -
        mean q (fun l => crossMismatch (rateChoice p q l) f) := by
  have hi : mean q (fun l => crossMismatch (rateChoice p q l) f -
      baseMismatch (rateChoice p q l)) ≤ f / 8 := by
    rw [← mean_const q (f / 8)]
    exact mean_mono q (fun l => cross_increment_bound _ hf)
  rw [mean_sub] at hi
  linarith [chosen_baseline_bias p q]

/-- Every violation has a positive-branch, two-rate MSC+CFN realization. -/
theorem constructive_reversal (p q : Weights L) (h : p.value ≠ q.value) :
    0 < imbalance p q / 3 ∧
    imbalance p q / 24 ≤
      mean p (fun l => baseMismatch (rateChoice p q l)) -
        mean q (fun l => crossMismatch (rateChoice p q l) (imbalance p q / 3)) := by
  have hd := imbalance_positive p q h
  constructor
  · positivity
  · have hb := chosen_reversal_bound p q (f := imbalance p q / 3) (by positivity)
    linarith

theorem universal_preservation_iff (p q : Weights L) :
    UniversallyPreserves p q ↔ p.value = q.value := by
  constructor
  · intro hs
    by_contra hn
    have hr := constructive_reversal p q hn
    have hd := imbalance_positive p q hn
    have hh := hs (rateChoice p q) (imbalance p q / 3) hr.1
    linarith [hr.2]
  · intro he b f hf
    have hm : mean p (fun l => baseMismatch (b l)) =
        mean q (fun l => baseMismatch (b l)) := by simp [mean, he]
    rw [hm]
    exact mean_strict q (fun l => cross_gap_positive _ hf)

end MultiplicityBalance
