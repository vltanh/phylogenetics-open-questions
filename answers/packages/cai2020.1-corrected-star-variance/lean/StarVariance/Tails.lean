module
public import StarVariance.TestDefs
public import StarVariance.Mass
public import StarVariance.Energy

set_option maxHeartbeats 1000000
@[expose] public section
namespace StarVariance

theorem cutoff_interval : 5 ≤ calibratedCut ∧ calibratedCut ≤ 6 := by
  have h₅ : Real.exp 5 < 20^2 := by
    rw [show (5:ℝ) = (5:ℕ) * (1:ℝ) by norm_num, Real.exp_natCast_mul]
    apply lt_trans (pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by norm_num))
    norm_num
  have h₃ : 20 < Real.exp 3 := by
    rw [show (3:ℝ) = (3:ℕ) * (1:ℝ) by norm_num, Real.exp_natCast_mul]
    apply lt_trans _ (pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num))
    norm_num
  have h₁ := (Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ)<20^2)).mpr h₅
  rw [Real.log_pow] at h₁
  have h₂ := (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 20)).mpr h₃
  norm_num at h₁
  unfold calibratedCut
  constructor <;> linarith

theorem threshold_signal (m : ℕ) (c : ℝ) (hm : 24 ≤ m) (hc : 5 ≤ c) (hc' : c ≤ 6) :
    m * (3*(1/72:ℚ)^24) ≤ degreeTwo m (indicator (pearson m c)) := by
  have h : ∀ x (e : Equiv.Perm (Fin 3)), indicator (pearson m c) (x ∘ e) =
      indicator (pearson m c) x := by
    intro x e
    have ht : (∑ i, ((x ∘ e) i : ℚ)^2) = ∑ i, (x i : ℚ)^2 :=
      Equiv.sum_comp e (fun i => (x i : ℚ)^2)
    unfold indicator pearson
    rw [ht]
  rw [radial_score _ _ h,← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left (positive_mass m 24 6 (by norm_num)
    (by norm_num) hm) (by positivity : (0:ℚ) ≤ m*3)) ?_
  rw [prob,← avg_mul]
  apply avg_mono
  intro x _
  let v : ℚ := 3 * (∑ i, (x i : ℚ)^2) - (m:ℚ)^2
  have h₅ : (m:ℝ)*5 ≤ m*c := mul_le_mul_of_nonneg_left hc (by positivity)
  have h₆ : (m:ℝ)*c ≤ m*6 := mul_le_mul_of_nonneg_left hc' (by positivity)
  change (m:ℚ)*3 * (if decide (v > (m:ℚ)*6) then 1 else 0) ≤
    (v - 2*m) * (if decide ((v:ℝ) > (m:ℝ)*c) then 1 else 0)
  simp only [decide_eq_true_eq]
  by_cases e : (v:ℝ) > (m:ℝ)*c
  · have e' : v > (m:ℚ)*5 := by exact_mod_cast h₅.trans_lt e
    rw [ite_eq_left e]
    split <;> linarith
  · have e' : ¬ v > (m:ℚ)*6 := by
      have : (v:ℝ) ≤ m*6 := (le_of_not_gt e).trans h₆
      exact not_lt_of_ge (by exact_mod_cast this)
    simp [e,e']

theorem pearson_gap (m : ℕ) (c : ℝ) (hm : 24 ≤ m) (hc : 5 ≤ c) (hc' : c ≤ 6)
    (s r : ℚ) (hs : 0 ≤ s) (he : s ≤ r) :
    (r^2-s^2)/8 * (3*(1/72:ℚ)^24)^2 ≤
      outlierJoint m (correlationJoint r) (pearson m c) -
      outlierJoint m (correlationJoint s) (pearson m c) := by
  exact energy_gap m (by omega) (indicator (pearson m c)) s r _ hs he
    (by positivity) (threshold_signal m c hm hc hc')

theorem uniform_gap (n m : ℕ) (hn : 6 ≤ n) (hm : 24 ≤ m)
    (s r : ℚ) (hs : 0 ≤ s) (he : s < r) (c : ℝ) (hc : 5 ≤ c) (hc' : c ≤ 6) :
    0 < minimumGap n s r ∧ minimumGap n s r ≤ tableVar n m r c - tableVar n m s c := by
  have hn' : 6 ≤ (n:ℚ) := by exact_mod_cast hn
  have h₂ : 0 < 3*((n:ℚ)-4)*(n-5:ℚ) := by
    have : 0 < (n:ℚ)-4 := by linarith
    have : 0 < (n:ℚ)-5 := by linarith
    positivity
  constructor
  · unfold minimumGap
    have hg := sub_pos.mpr (pow_lt_pow_left₀ he hs (by decide : 2 ≠ 0))
    have ha : (0:ℚ) < (1/20)*(1-1/20) := by norm_num
    positivity
  · have hg := pearson_gap m c hm hc hc' s r hs he.le
    unfold minimumGap tableVar starVariance varianceNumerator
    dsimp only
    rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left hg h₂.le]

end StarVariance
