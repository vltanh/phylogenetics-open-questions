import ScalarSupport.Observation

namespace ScalarSupport

open scoped BigOperators

variable {ι : Type*} [DecidableEq ι]

/-- Exact feasible bounds when the reported topology is a maximum, including ties. -/
theorem alternative_interval_properties (r : ℝ) (hr : (1 / 3 : ℝ) ≤ r) (hr1 : r ≤ 1) :
    0 ≤ alternativeLo r ∧ alternativeLo r ≤ alternativeHi r ∧
      alternativeHi r ≤ r ∧ alternativeLo r + alternativeHi r = 1 - r := by
  unfold alternativeLo alternativeHi
  by_cases h : r ≤ 1 / 2
  · rw [max_eq_right (by linarith : 0 ≤ 1 - 2 * r),
      min_eq_left (by linarith : r ≤ 1 - r)]
    constructor
    · linarith
    constructor
    · linarith
    constructor
    · exact le_rfl
    · ring
  · rw [max_eq_left (by linarith : 1 - 2 * r ≤ 0),
      min_eq_right (by linarith : 1 - r ≤ r)]
    constructor
    · exact le_rfl
    constructor
    · linarith
    constructor
    · linarith
    · ring

theorem interval_coordinate_bounds {l h x : ℝ}
    (hlh : l ≤ h) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    l ≤ l + (h - l) * x ∧ l + (h - l) * x ≤ h := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hlh) hx0]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hlh) (sub_nonneg.mpr hx1)]

/-- Lemma 1.2: every legitimate alternative pair is in the displayed interval. -/
theorem feasible_alternatives_iff (r q1 q2 : ℝ) (hr : (1 / 3 : ℝ) ≤ r)
    (hr1 : r ≤ 1) :
    (0 ≤ q1 ∧ 0 ≤ q2 ∧ q1 ≤ r ∧ q2 ≤ r ∧ r + q1 + q2 = 1) ↔
    (∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧
      q1 = alternativeLo r + (alternativeHi r - alternativeLo r) * x ∧
      q2 = alternativeLo r + (alternativeHi r - alternativeLo r) * (1 - x)) := by
  have props := alternative_interval_properties r hr hr1
  constructor
  · rintro ⟨hq1, hq2, hq1r, hq2r, hsum⟩
    have hlo : alternativeLo r ≤ q1 := by
      unfold alternativeLo
      exact max_le hq1 (by linarith)
    have hhi : q1 ≤ alternativeHi r := by
      unfold alternativeHi
      exact le_min hq1r (by linarith)
    by_cases heq : alternativeHi r = alternativeLo r
    · refine ⟨0, by norm_num, by norm_num, ?_, ?_⟩
      · nlinarith
      · nlinarith [props.2.2.2]
    · have hd : 0 < alternativeHi r - alternativeLo r := by
        have hlt : alternativeLo r < alternativeHi r :=
          lt_of_le_of_ne props.2.1 (Ne.symm heq)
        linarith
      refine ⟨(q1 - alternativeLo r) / (alternativeHi r - alternativeLo r),
        div_nonneg (by linarith) hd.le, ?_, ?_, ?_⟩
      · exact (div_le_one hd).2 (by linarith)
      · field_simp [ne_of_gt hd]
        ring
      · field_simp [ne_of_gt hd]
        nlinarith [props.2.2.2]
  · rintro ⟨x, hx0, hx1, rfl, rfl⟩
    have b1 := interval_coordinate_bounds props.2.1 hx0 hx1
    have b2 := interval_coordinate_bounds props.2.1
      (by linarith : 0 ≤ 1 - x) (by linarith : 1 - x ≤ 1)
    refine ⟨le_trans props.1 b1.1, le_trans props.1 b2.1,
      le_trans b1.2 props.2.2.1, le_trans b2.2 props.2.2.1, ?_⟩
    nlinarith [props.2.2.2]

theorem baseline_pos {u l : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hl : 0 ≤ l) :
    0 < baseline u l := by
  unfold baseline
  nlinarith [mul_nonneg hu0.le hl]

theorem interval_profile_sum (r l h x : ι → ℝ) (i : ι)
    (hsum : l i + h i = 1 - r i) :
    (∑ j : Fin 3, intervalProfile r l h x i j) = 1 := by
  simp only [intervalProfile, Fin.sum_univ_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.sum_univ_zero, add_zero]
  nlinarith

/-- The full feasible interval of alternative probabilities has the same product model. -/
theorem interval_posterior (s : Finset ι) (u : ℝ) (r l h x : ι → ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) (hl : ∀ i ∈ s, 0 ≤ l i)
    (hsum : ∀ i ∈ s, l i + h i = 1 - r i) :
    localPosterior s u (intervalProfile r l h x) =
      support (∏ i ∈ s, ((1 - u) + 3 * u * r i) / baseline u (l i)) s
        (fun i => 1 + 3 * u * (h i - l i) / baseline u (l i)) x := by
  let b : ι → ℝ := fun i => baseline u (l i) / 3
  let c : ι → ℝ := fun i => ((1 - u) + 3 * u * r i) / baseline u (l i)
  let a : ι → ℝ := fun i => 1 + 3 * u * (h i - l i) / baseline u (l i)
  have hbase : ∀ i ∈ s, baseline u (l i) ≠ 0 :=
    fun i hi => ne_of_gt (baseline_pos hu0 hu1 (hl i hi))
  have h0 : ∀ i ∈ s, observedProb u (intervalProfile r l h x i) 0 = b i * c i := by
    intro i hi
    rw [observed_prob_formula _ _ _ (interval_profile_sum _ _ _ _ _ (hsum i hi))]
    simp only [intervalProfile, Matrix.cons_val_zero]
    dsimp [b, c]
    field_simp [hbase i hi]
    ring
  have h1 : ∀ i ∈ s, observedProb u (intervalProfile r l h x i) 1 =
      b i * factor (a i) (x i) := by
    intro i hi
    rw [observed_prob_formula _ _ _ (interval_profile_sum _ _ _ _ _ (hsum i hi))]
    simp only [intervalProfile, Matrix.cons_val_succ, Matrix.cons_val_zero]
    dsimp [b, a, factor]
    field_simp [hbase i hi]
    unfold baseline
    ring
  have h2 : ∀ i ∈ s, observedProb u (intervalProfile r l h x i) 2 =
      b i * factor (a i) (1 - x i) := by
    intro i hi
    rw [observed_prob_formula _ _ _ (interval_profile_sum _ _ _ _ _ (hsum i hi))]
    simp only [intervalProfile, Matrix.cons_val_succ, Matrix.cons_val_zero]
    dsimp [b, a, factor]
    field_simp [hbase i hi]
    unfold baseline
    ring
  have p0 : profileProb s u (intervalProfile r l h x) 0 =
      (∏ i ∈ s, b i) * (∏ i ∈ s, c i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl h0
  have p1 : profileProb s u (intervalProfile r l h x) 1 =
      (∏ i ∈ s, b i) * leftProduct s a x := by
    rw [leftProduct, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl h1
  have p2 : profileProb s u (intervalProfile r l h x) 2 =
      (∏ i ∈ s, b i) * rightProduct s a x := by
    rw [rightProduct, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl h2
  have hD : (∏ i ∈ s, b i) ≠ 0 := ne_of_gt (Finset.prod_pos (fun i hi =>
    div_pos (baseline_pos hu0 hu1 (hl i hi)) (by norm_num : (0 : ℝ) < 3)))
  unfold localPosterior
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, p0, p1, p2]
  rw [← mul_add, ← mul_add, mul_div_mul_left _ _ hD]
  rfl

theorem interval_ratios_and_C (s : Finset ι) (u : ℝ) (r : ι → ℝ)
    (hu0 : 0 < u) (hu1 : u < 1)
    (hr : ∀ i ∈ s, (1 / 3 : ℝ) ≤ r i ∧ r i ≤ 1) :
    Ratios s (fun i => 1 + 3 * u * (alternativeHi (r i) - alternativeLo (r i)) /
      baseline u (alternativeLo (r i))) ∧
    0 < ∏ i ∈ s, ((1 - u) + 3 * u * r i) / baseline u (alternativeLo (r i)) := by
  have props := fun i hi => alternative_interval_properties (r i) (hr i hi).1 (hr i hi).2
  constructor
  · intro i hi
    have hn : 0 ≤ 3 * u * (alternativeHi (r i) - alternativeLo (r i)) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (props i hi).2.1)
    have hb := baseline_pos hu0 hu1 (props i hi).1
    linarith [div_nonneg hn hb.le]
  · apply Finset.prod_pos
    intro i hi
    apply div_pos
    · have hri : 0 ≤ r i := by linarith [(hr i hi).1]
      nlinarith [mul_nonneg hu0.le hri]
    · exact baseline_pos hu0 hu1 (props i hi).1

/-- Actual posterior certificates for every scalar support in [1/3,1]. -/
theorem reported_threshold_iff (s : Finset ι) (u τ : ℝ) (r : ι → ℝ)
    (hu0 : 0 < u) (hu1 : u < 1)
    (hr : ∀ i ∈ s, (1 / 3 : ℝ) ≤ r i ∧ r i ≤ 1) :
    (∃ x : ι → ℝ, Cube s x ∧ τ ≤ localPosterior s u
      (intervalProfile r (fun i => alternativeLo (r i))
        (fun i => alternativeHi (r i)) x)) ↔
    (∃ b : ι → Bool, τ ≤ localPosterior s u
      (intervalProfile r (fun i => alternativeLo (r i))
        (fun i => alternativeHi (r i)) (corner b))) := by
  have props := fun i hi => alternative_interval_properties (r i) (hr i hi).1 (hr i hi).2
  have hsum : ∀ i ∈ s, alternativeLo (r i) + alternativeHi (r i) = 1 - r i :=
    fun i hi => (props i hi).2.2.2
  have hlo : ∀ i ∈ s, 0 ≤ alternativeLo (r i) := fun i hi => (props i hi).1
  have cert := interval_ratios_and_C s u r hu0 hu1 hr
  simp_rw [interval_posterior s u r (fun i => alternativeLo (r i))
    (fun i => alternativeHi (r i)) _ hu0 hu1 hlo hsum]
  exact threshold_corner_iff _ τ s _ cert.2 cert.1

end ScalarSupport
