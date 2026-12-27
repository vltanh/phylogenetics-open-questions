import RateCurvature.Quadratic

namespace RateCurvature

noncomputable section

variable {ι : Type*} [Fintype ι]

theorem tailTime_zero (a δ : ℝ) : tailTime a δ 0 = 0 := by
  simp [tailTime]

theorem finiteMoment_derivative (w r : ι → ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (finiteMoment w r k) (-finiteMoment w r (k + 1) t) t := by
  have h : HasDerivAt (finiteMoment w r k)
      (∑ i, (w i * (Real.exp (-r i * t) * (-r i))) * r i ^ k) t := by
    simpa only [finiteMoment, id_eq, mul_one] using!
      (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        (((((hasDerivAt_id t).const_mul (-r i)).exp).const_mul (w i)).mul_const (r i ^ k)))
  convert h using 1
  unfold finiteMoment
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [pow_succ]
  ring

theorem finiteLaplace_pos (w r : ι → ℝ) (j : ι) (hw : ∀ i, 0 < w i) (t : ℝ) :
    0 < finiteMoment w r 0 t := by
  unfold finiteMoment
  simp only [pow_zero, mul_one]
  apply Finset.sum_pos
  · intro i hi
    exact mul_pos (hw i) (Real.exp_pos _)
  · exact ⟨j, Finset.mem_univ j⟩

theorem finite_gamma_second_derivative {β : ℝ} (hβ : β ≠ 0)
    (w r : ι → ℝ) (j : ι) (hw : ∀ i, 0 < w i) (t : ℝ) :
    deriv (deriv (gammaDistance β (finiteMoment w r 0))) t =
      gammaCurvature β (finiteMoment w r 0) (finiteMoment w r 1) (finiteMoment w r 2) t := by
  exact gamma_second_derivative hβ (finiteLaplace_pos w r j hw)
    (finiteMoment_derivative w r 0) (finiteMoment_derivative w r 1) t

theorem finite_variance_bound (w r : ι → ℝ) (j : ι) {a b : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hr : ∀ i, a ≤ r i ∧ r i ≤ b) (hj : r j = a) :
    a ≤ weightedMean w r ∧
      weightedSecond w r - (weightedMean w r) ^ 2 ≤ (b - a) ^ 2 * (1 - w j) := by
  classical
  have hmean : a ≤ weightedMean w r := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_left (hr i).1 (hw i)
    simpa only [weightedMean, ← Finset.sum_mul, hsum, one_mul] using h
  have hcentral : (∑ i, w i * (r i - a) ^ 2) ≤ (b - a) ^ 2 * (1 - w j) := by
    have hterm : ∀ i, w i * (r i - a) ^ 2 ≤
        (b - a) ^ 2 * w i - if i = j then (b - a) ^ 2 * w j else 0 := by
      intro i
      by_cases hij : i = j
      · subst i
        simp [hj]
      · simp only [hij, if_false, sub_zero]
        have hs : (r i - a) ^ 2 ≤ (b - a) ^ 2 := by
          rcases hr i with ⟨hl, hu⟩
          nlinarith
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left hs (hw i)
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hterm i
    simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_one, mul_sub] using h
  have hid : (∑ i, w i * (r i - a) ^ 2) =
      weightedSecond w r - 2 * a * weightedMean w r + a ^ 2 := by
    calc
      (∑ i, w i * (r i - a) ^ 2) =
          ∑ i, (w i * r i ^ 2 - (2 * a) * (w i * r i) + a ^ 2 * w i) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = weightedSecond w r - 2 * a * weightedMean w r + a ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, hsum, mul_one, weightedMean, weightedSecond]
  refine ⟨hmean, ?_⟩
  have hs := sq_nonneg (weightedMean w r - a)
  rw [hid] at hcentral
  nlinarith

theorem tilted_normalized (w r : ι → ℝ) (j : ι) (hw : ∀ i, 0 < w i) (t : ℝ) :
    (∀ i, 0 ≤ tiltedWeight w r t i) ∧ (∑ i, tiltedWeight w r t i) = 1 ∧
      weightedMean (tiltedWeight w r t) r = finiteMoment w r 1 t / finiteMoment w r 0 t ∧
      weightedSecond (tiltedWeight w r t) r = finiteMoment w r 2 t / finiteMoment w r 0 t := by
  have hL := finiteLaplace_pos w r j hw t
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    exact (div_pos (mul_pos (hw i) (Real.exp_pos _)) hL).le
  · unfold tiltedWeight
    rw [← Finset.sum_div]
    simpa only [finiteMoment, pow_zero, mul_one] using div_self (ne_of_gt hL)
  · unfold weightedMean tiltedWeight finiteMoment
    simp only [pow_one, div_mul_eq_mul_div, Finset.sum_div]
  · unfold weightedSecond tiltedWeight finiteMoment
    simp only [div_mul_eq_mul_div, Finset.sum_div]

theorem curvature_positive_of_tail {a β μ v D q : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hμ : a ≤ μ) (hv : v ≤ D ^ 2 * q)
    (hsmall : β * D ^ 2 * q < a ^ 2) : 0 < μ ^ 2 - β * v := by
  have hmul := mul_le_mul_of_nonneg_left hv hβ.le
  have hsq : a ^ 2 ≤ μ ^ 2 := by nlinarith
  nlinarith

theorem finite_curvature_positive_of_tilted_tail {a b β : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (w r : ι → ℝ) (j : ι)
    (hw : ∀ i, 0 < w i) (hr : ∀ i, a ≤ r i ∧ r i ≤ b) (hj : r j = a) (t : ℝ)
    (hsmall : β * (b - a) ^ 2 * (1 - tiltedWeight w r t j) < a ^ 2) :
    0 < deriv (deriv (gammaDistance β (finiteMoment w r 0))) t := by
  have hnorm := tilted_normalized w r j hw t
  have hv := finite_variance_bound (tiltedWeight w r t) r j hnorm.1 hnorm.2.1 hr hj
  have hpos := curvature_positive_of_tail ha hβ hv.1 hv.2 hsmall
  rw [hnorm.2.2.1, hnorm.2.2.2] at hpos
  have hL := finiteLaplace_pos w r j hw t
  have hnum : 0 < (β + 1) * (finiteMoment w r 1 t) ^ 2 -
      β * finiteMoment w r 0 t * finiteMoment w r 2 t := by
    have hmul := mul_pos hpos (sq_pos_of_pos hL)
    field_simp [ne_of_gt hL] at hmul
    nlinarith
  rw [finite_gamma_second_derivative (ne_of_gt hβ) w r j hw t]
  unfold gammaCurvature
  exact mul_pos (by positivity) hnum

theorem finite_tilted_tail_bound {a δ t : ℝ} (w r : ι → ℝ) (j : ι)
    (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (hj : r j = a) (hgap : ∀ i, i ≠ j → a + δ ≤ r i) (ht : 0 ≤ t) :
    1 - tiltedWeight w r t j ≤ ((1 - w j) / w j) * Real.exp (-δ * t) := by
  classical
  have hL := finiteLaplace_pos w r j hw t
  have hwj : w j ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun i _ => (hw i).le) (Finset.mem_univ j)
  have hC : 0 ≤ (1 - w j) / w j := div_nonneg (by linarith) (hw j).le
  have hsingle : w j * Real.exp (-a * t) ≤ finiteMoment w r 0 t := by
    have h := Finset.single_le_sum
      (s := Finset.univ) (f := fun i => w i * Real.exp (-r i * t))
      (fun i _ => (mul_pos (hw i) (Real.exp_pos _)).le) (Finset.mem_univ j)
    simpa only [finiteMoment, pow_zero, mul_one, hj] using h
  have htail : finiteMoment w r 0 t - w j * Real.exp (-a * t) ≤
      (1 - w j) * Real.exp (-a * t) * Real.exp (-δ * t) := by
    have hterm : ∀ i, w i * Real.exp (-r i * t) -
        (if i = j then w j * Real.exp (-a * t) else 0) ≤
        (w i - if i = j then w j else 0) * Real.exp (-a * t) * Real.exp (-δ * t) := by
      intro i
      by_cases hij : i = j
      · subst i
        simp [hj]
      · simp only [hij, if_false, sub_zero]
        have he : Real.exp (-r i * t) ≤ Real.exp (-a * t + -δ * t) := by
          apply Real.exp_le_exp.mpr
          have hg := mul_le_mul_of_nonneg_right (hgap i hij) ht
          nlinarith
        rw [Real.exp_add] at he
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left he (hw i).le
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hterm i
    simpa only [finiteMoment, pow_zero, mul_one, ← Finset.sum_mul,
      Finset.sum_sub_distrib, hsum, Finset.sum_ite_eq', Finset.mem_univ, if_true] using h
  have hmul := mul_le_mul_of_nonneg_left hsingle
    (mul_nonneg hC (Real.exp_pos (-δ * t)).le)
  have hid : (((1 - w j) / w j) * Real.exp (-δ * t)) *
      (w j * Real.exp (-a * t)) =
      (1 - w j) * Real.exp (-a * t) * Real.exp (-δ * t) := by
    field_simp [ne_of_gt (hw j)] <;> ring
  rw [hid] at hmul
  have hnum := le_trans htail hmul
  unfold tiltedWeight
  rw [hj]
  have heq : 1 - w j * Real.exp (-a * t) / finiteMoment w r 0 t =
      (finiteMoment w r 0 t - w j * Real.exp (-a * t)) / finiteMoment w r 0 t := by
    field_simp [ne_of_gt hL] <;> ring
  rw [heq]
  exact (div_le_iff₀ hL).2 hnum

theorem finite_exponential_tail_certificate {a b β δ t : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (w r : ι → ℝ) (j : ι)
    (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (hr : ∀ i, a ≤ r i ∧ r i ≤ b) (hj : r j = a)
    (hgap : ∀ i, i ≠ j → a + δ ≤ r i) (ht : 0 ≤ t)
    (hsmall : β * (b - a) ^ 2 * (((1 - w j) / w j) * Real.exp (-δ * t)) < a ^ 2) :
    0 < deriv (deriv (gammaDistance β (finiteMoment w r 0))) t := by
  apply finite_curvature_positive_of_tilted_tail ha hβ w r j hw hr hj t
  have htail := finite_tilted_tail_bound w r j hw hsum hj hgap ht
  have hmul := mul_le_mul_of_nonneg_left htail (mul_nonneg hβ.le (sq_nonneg (b - a)))
  exact lt_of_le_of_lt hmul hsmall

theorem exponential_below_after {a δ D t : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hD : 0 ≤ D) (ht : tailTime a δ D < t) : D * Real.exp (-δ * t) < a ^ 2 := by
  by_cases hzero : D = 0
  · rw [hzero, zero_mul]
    exact sq_pos_of_pos ha
  · have hDp : 0 < D := lt_of_le_of_ne hD (Ne.symm hzero)
    have hsq := sq_pos_of_pos ha
    have hq := div_pos hDp hsq
    have hlog : Real.log (D / a ^ 2) < t * δ := by
      apply (div_lt_iff₀ hδ).1
      exact lt_of_le_of_lt (le_max_right 0 _) ht
    have he : Real.exp (-δ * t) < Real.exp (-Real.log (D / a ^ 2)) := by
      apply Real.exp_lt_exp.mpr
      nlinarith
    rw [Real.exp_neg, Real.exp_log hq] at he
    have hm := mul_lt_mul_of_pos_left he hDp
    have hid : D * (D / a ^ 2)⁻¹ = a ^ 2 := by
      field_simp [hzero, ne_of_gt hsq]
    rwa [hid] at hm

theorem finite_eventual_convexity {a b β δ : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hδ : 0 < δ) (w r : ι → ℝ) (j : ι)
    (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (hr : ∀ i, a ≤ r i ∧ r i ≤ b) (hj : r j = a)
    (hgap : ∀ i, i ≠ j → a + δ ≤ r i) (t : ℝ)
    (ht : tailTime a δ (β * (b - a) ^ 2 * ((1 - w j) / w j)) < t) :
    0 < deriv (deriv (gammaDistance β (finiteMoment w r 0))) t := by
  classical
  have hwj : w j ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun i _ => (hw i).le) (Finset.mem_univ j)
  have hD : 0 ≤ β * (b - a) ^ 2 * ((1 - w j) / w j) := by
    apply mul_nonneg (mul_nonneg hβ.le (sq_nonneg _))
    exact div_nonneg (sub_nonneg.mpr hwj) (hw j).le
  have htime : 0 ≤ t := le_of_lt (lt_of_le_of_lt (le_max_left 0 _) ht)
  apply finite_exponential_tail_certificate ha hβ w r j hw hsum hr hj hgap htime
  simpa only [mul_assoc] using exponential_below_after ha hδ hD ht

end
end RateCurvature
