import ProjectiveCollapse.Main

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ProjectiveCollapse

theorem exp_set_integral_bound (r : ℝ) (hr : 0 < r) (s : Set ℝ)
    (hs : MeasurableSet s) (f : Weight) (B : ℝ≥0∞)
    (hf : ∀ x ∈ s, f x ≤ B) :
    (∫⁻ x in s, f x ∂ProbabilityTheory.expMeasure r) ≤ B := by
  letI := ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  calc
    (∫⁻ x in s, f x ∂ProbabilityTheory.expMeasure r)
      ≤ ∫⁻ x in s, B ∂ProbabilityTheory.expMeasure r := setLIntegral_mono' hs hf
    _ = B * ProbabilityTheory.expMeasure r s := setLIntegral_const s B
    _ ≤ B * 1 := mul_le_mul_of_nonneg_left prob_le_one zero_le
    _ = B := mul_one B

theorem avg_bound (r : ℝ) (hr : 0 < r) (f : Weight) (B : ℝ≥0∞)
    (hf : ∀ x, f x ≤ B) : avg r f ≤ B :=
  exp_set_integral_bound r hr _ measurableSet_Ioi f B (fun x _ => hf x)

theorem initial_bound (t : ℝ) (f : Weight) (B : ℝ≥0∞)
    (hf : ∀ x ∈ Ioo 0 t, f x ≤ B) : initialAvg t f ≤ B :=
  exp_set_integral_bound 1 (by norm_num) _ measurableSet_Ioo f B hf

theorem survival_le_one (r t : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t) : survival r t ≤ 1 := by
  apply ENNReal.ofReal_le_one.mpr
  apply Real.exp_le_one_iff.mpr
  nlinarith

theorem root_choice_bound (j : Fin 3) (r : ℝ) (h : Weight) (hh : ∀ l, h l ≤ 1) :
    rootChoice j r h ≤ 1 := by
  unfold rootChoice
  split_ifs
  · apply avg_bound 3 (by norm_num)
    intro x
    exact avg_bound 1 (by norm_num) _ 1 (fun z => hh _)
  · exact avg_bound 3 (by norm_num) _ 1 (fun x => hh _)

theorem root_continuation_bound (r : ℝ) (h : Weight) (hh : ∀ l, h l ≤ 1) :
    rootContinuation r h ≤ 1 := by
  have hs : (∑ j : Fin 3, rootChoice j r h) ≤ ∑ _j : Fin 3, (1 : ℝ≥0∞) :=
    Finset.sum_le_sum (fun j _ => root_choice_bound j r h hh)
  calc
    rootContinuation r h ≤ (1/3 : ℝ≥0∞) * (∑ _j : Fin 3, (1 : ℝ≥0∞)) :=
      mul_le_mul_of_nonneg_left hs zero_le
    _ = 1 := by norm_num <;> exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

theorem root_score_bound (q : Fin 3) (h : Weight) (hh : ∀ l, h l ≤ 1) :
    rootScore q h ≤ 1 := by
  have hs : (∑ p : Fin 6, ∑ j : Fin 3,
      if (geneHistory p j).quartet = q then rootChoice j 0 h else 0) ≤
      ∑ _p : Fin 6, ∑ _j : Fin 3, (1 : ℝ≥0∞) := by
    apply Finset.sum_le_sum
    intro p hp
    apply Finset.sum_le_sum
    intro j hj
    split_ifs
    · exact root_choice_bound j 0 h hh
    · exact zero_le
  calc
    rootScore q h ≤ (1/18 : ℝ≥0∞) *
        (∑ _p : Fin 6, ∑ _j : Fin 3, (1 : ℝ≥0∞)) := mul_le_mul_of_nonneg_left hs zero_le
    _ = 1 := by norm_num <;> exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

theorem after_first_bound (t r : ℝ) (ht : 0 ≤ t) (h : Weight) (hh : ∀ l, h l ≤ 1) :
    afterFirst t r h ≤ 2 := by
  have h1 := initial_bound t (fun y => h (r+y)) 1 (fun _ _ => hh _)
  have h2 := mul_le_mul' (survival_le_one 1 t (by norm_num) ht)
    (root_continuation_bound (r+t) h hh)
  calc
    afterFirst t r h ≤ 1 + 1 * 1 := add_le_add h1 h2
    _ = 2 := by norm_num

theorem background_bound (t : ℝ) (ht : 0 ≤ t) (q : Fin 3)
    (h : Weight) (hh : ∀ l, h l ≤ 1) : caterpillarBackground t q h ≤ 3 := by
  have h1 := mul_le_mul' (survival_le_one 3 t (by norm_num) ht) (root_score_bound q h hh)
  have h2 : (∫⁻ x in Ioo 0 t, abcAverage q (afterFirst (t-x) 0 h)
      ∂ProbabilityTheory.expMeasure 3) ≤ 2 := by
    apply exp_set_integral_bound 3 (by norm_num) _ measurableSet_Ioo _ 2
    intro x hx
    rw [abc_average_equal]
    calc
      (1/3 : ℝ≥0∞) * afterFirst (t-x) 0 h ≤ 1 * 2 :=
        mul_le_mul' (by norm_num) (after_first_bound (t-x) 0 (by linarith [hx.2]) h hh)
      _ = 2 := one_mul _
  calc
    caterpillarBackground t q h ≤ 1 * 1 + 2 := add_le_add h1 h2
    _ = 3 := by norm_num

theorem balanced_wrong_finite (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (q : Fin 3) (hq : q ≠ 0) (h : Weight) (hh : ∀ l, h l ≤ 1) :
    balancedScore s t q h ≠ ∞ := by
  apply ne_top_of_le_ne_top (by norm_num : (1 : ℝ≥0∞) ≠ ∞)
  simp only [balancedScore, if_neg hq, add_zero]
  simpa using mul_le_mul' (survival_le_one 1 (s+t) (by norm_num) (by linarith))
    (root_score_bound q h hh)

theorem caterpillar_wrong_finite (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (q : Fin 3) (hq : q ≠ 0) (h : Weight) (hh : ∀ l, h l ≤ 1) :
    caterpillarScore s t q h ≠ ∞ := by
  apply ne_top_of_le_ne_top (by norm_num : (3 : ℝ≥0∞) ≠ ∞)
  simp only [caterpillarScore, if_neg hq, add_zero]
  simpa using mul_le_mul' (survival_le_one 1 s (by norm_num) hs)
    (background_bound t ht q h hh)

theorem threshold_bounded (τ l : ℝ) : thresholdWeight τ l ≤ 1 := by
  simp only [thresholdWeight]
  split_ifs <;> simp

theorem poisson_bounded (rate l : ℝ) : poissonWeight rate l ≤ 1 := by
  apply ENNReal.ofReal_le_one.mpr
  have := Real.exp_pos (-rate*l)
  linarith

/-- Strict correct signal for any tail-positive bounded retention, both rooted shapes. -/
theorem strict_quartet_signal (s t : ℝ) (hs : 0 < s) (ht : 0 ≤ t)
    (q : Fin 3) (hq : q ≠ 0) (h : Weight) (hb : ∀ l, h l ≤ 1) (hp : tailPositive h) :
    balancedScore s t q h < balancedScore s t 0 h ∧
    caterpillarScore s t q h < caterpillarScore s t 0 h := by
  exact ⟨balanced_strict s t hs q hq h hp (balanced_wrong_finite s t hs.le ht q hq h hb),
    caterpillar_strict s t hs ht q hq h hp (caterpillar_wrong_finite s t hs.le ht q hq h hb)⟩

theorem threshold_signal (s t τ : ℝ) (hs : 0 < s) (ht : 0 ≤ t)
    (q : Fin 3) (hq : q ≠ 0) :
    balancedScore s t q (thresholdWeight τ) < balancedScore s t 0 (thresholdWeight τ) ∧
    caterpillarScore s t q (thresholdWeight τ) < caterpillarScore s t 0 (thresholdWeight τ) := by
  exact strict_quartet_signal s t hs ht q hq _ (threshold_bounded τ) (threshold_tail_positive τ)

theorem poisson_signal (s t rate : ℝ) (hs : 0 < s) (ht : 0 ≤ t) (hrate : 0 < rate)
    (q : Fin 3) (hq : q ≠ 0) :
    balancedScore s t q (poissonWeight rate) < balancedScore s t 0 (poissonWeight rate) ∧
    caterpillarScore s t q (poissonWeight rate) < caterpillarScore s t 0 (poissonWeight rate) := by
  exact strict_quartet_signal s t hs ht q hq _ (poisson_bounded rate) (poisson_tail_positive rate hrate)

end ProjectiveCollapse
