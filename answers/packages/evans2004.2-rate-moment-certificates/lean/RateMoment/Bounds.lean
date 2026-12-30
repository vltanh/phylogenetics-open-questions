module

public import RateMoment.Defs

@[expose] public section

noncomputable section
open scoped BigOperators
open Set

namespace RateMoment

variable {ι : Type*} [Fintype ι]

lemma exp_tangent (x y : ℝ) :
    Real.exp x * (1 + y - x) ≤ Real.exp y := by
  calc
    Real.exp x * (1 + y - x) ≤ Real.exp x * Real.exp (y - x) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg x)
      linarith [Real.add_one_le_exp (y - x)]
    _ = Real.exp y := by rw [← Real.exp_add]; congr 1; ring

lemma exp_tangent_strict {x y : ℝ} (h : y ≠ x) :
    Real.exp x * (1 + y - x) < Real.exp y := by
  have hne : y - x ≠ 0 := sub_ne_zero.mpr h
  calc
    Real.exp x * (1 + y - x) < Real.exp x * Real.exp (y - x) := by
      apply mul_lt_mul_of_pos_left _ (Real.exp_pos x)
      linarith [Real.add_one_lt_exp hne]
    _ = Real.exp y := by rw [← Real.exp_add]; congr 1; ring

lemma tangent_sum (w x : ι → ℝ) (hw : ∑ i, w i = 1) :
    (∑ i, w i * (Real.exp (∑ j, w j * x j) *
      (1 + x i - ∑ j, w j * x j))) = Real.exp (∑ i, w i * x i) := by
  let m : ℝ := ∑ i, w i * x i
  change (∑ i, w i * (Real.exp m * (1 + x i - m))) = Real.exp m
  calc
    (∑ i, w i * (Real.exp m * (1 + x i - m))) =
        Real.exp m * (1 - m) * (∑ i, w i) +
          Real.exp m * (∑ i, w i * x i) := by
      calc
        (∑ i, w i * (Real.exp m * (1 + x i - m))) =
            ∑ i, (Real.exp m * (1 - m) * w i + Real.exp m * (w i * x i)) := by
          apply Finset.sum_congr rfl; intro i _; ring
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = Real.exp m := by rw [hw]; change _ + Real.exp m * m = _; ring

lemma weighted_jensen (w x : ι → ℝ) (hn : ∀ i, 0 ≤ w i)
    (hw : ∑ i, w i = 1) :
    Real.exp (∑ i, w i * x i) ≤ ∑ i, w i * Real.exp (x i) := by
  rw [← tangent_sum w x hw]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (exp_tangent _ _) (hn i)

lemma weighted_jensen_strict (w x : ι → ℝ) (hn : ∀ i, 0 ≤ w i)
    (hw : ∑ i, w i = 1) (k : ι) (hk : 0 < w k)
    (hne : x k ≠ ∑ i, w i * x i) :
    Real.exp (∑ i, w i * x i) < ∑ i, w i * Real.exp (x i) := by
  rw [← tangent_sum w x hw]
  apply Finset.sum_lt_sum
  · intro i _
    exact mul_le_mul_of_nonneg_left (exp_tangent _ _) (hn i)
  · exact ⟨k, Finset.mem_univ k,
      mul_lt_mul_of_pos_left (exp_tangent_strict hne) hk⟩

lemma correlation_zero (μ : RateLaw ι) : correlation μ 0 = 1 := by
  simpa [correlation] using μ.total

lemma secondMoment_nonneg (μ : RateLaw ι) : 0 ≤ secondMoment μ := by
  exact Finset.sum_nonneg fun i _ => mul_nonneg (μ.weight_nonneg i) (sq_nonneg _)

/-- `prop:envelope` Ordinary exponential lower bound. -/
theorem correlation_lower (μ : RateLaw ι) (t : ℝ) :
    Real.exp (-t) ≤ correlation μ t := by
  have hmean : (∑ i, μ.weight i * (-t * μ.rate i)) = -t := by
    calc
      (∑ i, μ.weight i * (-t * μ.rate i)) = -t * (∑ i, μ.weight i * μ.rate i) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ = -t := by rw [μ.mean]; ring
  simpa only [hmean, correlation] using
    weighted_jensen μ.weight (fun i => -t * μ.rate i) μ.weight_nonneg μ.total

lemma correlation_le_one (μ : RateLaw ι) {t : ℝ} (ht : 0 ≤ t) :
    correlation μ t ≤ 1 := by
  calc
    correlation μ t ≤ ∑ i, μ.weight i * 1 := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (μ.weight_nonneg i)
      exact (Real.exp_le_one_iff).2 (by nlinarith [mul_nonneg ht (μ.rate_nonneg i)])
    _ = 1 := by simpa using μ.total

lemma slope_jensen (μ : RateLaw ι) (t : ℝ) :
    Real.exp (-t * secondMoment μ) ≤ tiltedSlope μ t := by
  have hmean : (∑ i, (μ.weight i * μ.rate i) * (-t * μ.rate i)) =
      -t * secondMoment μ := by
    dsimp [secondMoment]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h := weighted_jensen (fun i => μ.weight i * μ.rate i)
    (fun i => -t * μ.rate i)
    (fun i => mul_nonneg (μ.weight_nonneg i) (μ.rate_nonneg i)) μ.mean
  simpa only [hmean, tiltedSlope] using h

/-- `prop:envelope` The size-biased lower bound controls the inverse. -/
theorem slope_lower (μ : RateLaw ι) {M t : ℝ} (hM : secondMoment μ ≤ M)
    (ht : 0 ≤ t) : Real.exp (-M * t) ≤ tiltedSlope μ t := by
  calc
    Real.exp (-M * t) ≤ Real.exp (-t * secondMoment μ) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hM ht]
    _ ≤ tiltedSlope μ t := slope_jensen μ t

lemma hasDerivAt_correlation (μ : RateLaw ι) (t : ℝ) :
    HasDerivAt (correlation μ) (-tiltedSlope μ t) t := by
  have hi : ∀ i ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun u : ℝ => μ.weight i * Real.exp (-u * μ.rate i))
        (-(μ.weight i * μ.rate i * Real.exp (-t * μ.rate i))) t := by
    intro i _
    convert (((hasDerivAt_id t).const_mul (-μ.rate i)).exp.const_mul
      (μ.weight i)) using 1
    · funext u
      simp only [id_eq, neg_mul, mul_comm (μ.rate i) u]
    · simp only [id_eq, mul_one, neg_mul, mul_comm (μ.rate i) t]
      ring
  change HasDerivAt (fun u : ℝ => ∑ i, μ.weight i * Real.exp (-u * μ.rate i))
    (-tiltedSlope μ t) t
  simpa only [tiltedSlope, Finset.sum_neg_distrib] using
    HasDerivAt.fun_sum hi

lemma hasDerivAt_upper {M : ℝ} (hM : M ≠ 0) (t : ℝ) :
    HasDerivAt (upperEnvelope M) (-Real.exp (-M * t)) t := by
  have h := (((hasDerivAt_id t).const_mul (-M)).exp.div_const M).const_add (1 - 1 / M)
  convert h using 1
  · rfl
  · simp only [id_eq, mul_one]
    field_simp [hM]

/-- `prop:envelope` Sharp upper envelope. -/
theorem correlation_upper (μ : RateLaw ι) {M t : ℝ}
    (hM : 1 ≤ M) (h2 : secondMoment μ ≤ M) (ht : 0 ≤ t) :
    correlation μ t ≤ upperEnvelope M t := by
  have hM0 : M ≠ 0 := by linarith
  let f : ℝ → ℝ := correlation μ - upperEnvelope M
  have hd : ∀ u, HasDerivAt f (-tiltedSlope μ u + Real.exp (-M * u)) u := by
    intro u
    have h : HasDerivAt f (-tiltedSlope μ u - -Real.exp (-M * u)) u :=
      (hasDerivAt_correlation μ u).sub (hasDerivAt_upper hM0 u)
    simpa only [sub_neg_eq_add] using h
  have ha : AntitoneOn f (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).hasDerivWithinAt)
    intro u hu
    have hu0 : 0 ≤ u := interior_subset hu
    linarith [slope_lower μ h2 hu0]
  have h := ha (self_mem_Ici (a := (0 : ℝ))) ht ht
  have hz : f 0 = 0 := by simp [f, correlation_zero, upperEnvelope]
  rw [hz] at h
  dsimp [f] at h
  linarith

lemma exists_active_ne (μ : RateLaw ι) {M : ℝ} (hM : 1 < M) :
    ∃ i, 0 < μ.weight i ∧ μ.rate i ≠ M := by
  by_contra h
  push Not at h
  have heq : ∀ i, μ.weight i * μ.rate i = μ.weight i * M := by
    intro i
    rcases (μ.weight_nonneg i).eq_or_lt with hi | hi
    · rw [← hi]; ring
    · rw [h i hi]
  have hm : (1 : ℝ) = M := by
    calc
      1 = ∑ i, μ.weight i * μ.rate i := μ.mean.symm
      _ = ∑ i, μ.weight i * M := Finset.sum_congr rfl (fun i _ => heq i)
      _ = M := by rw [← Finset.sum_mul, μ.total]; ring
  linarith

lemma slope_lower_strict (μ : RateLaw ι) (hp : Positive μ) {M t : ℝ}
    (hM : 1 < M) (h2 : secondMoment μ ≤ M) (ht : 0 < t) :
    Real.exp (-M * t) < tiltedSlope μ t := by
  rcases h2.lt_or_eq with hlt | heq
  · calc
      Real.exp (-M * t) < Real.exp (-t * secondMoment μ) := by
        apply Real.exp_lt_exp.mpr
        nlinarith [mul_lt_mul_of_pos_right hlt ht]
      _ ≤ tiltedSlope μ t := slope_jensen μ t
  · obtain ⟨k, hkw, hkr⟩ := exists_active_ne μ hM
    have hmean : (∑ i, (μ.weight i * μ.rate i) * (-t * μ.rate i)) = -M * t := by
      calc
        (∑ i, (μ.weight i * μ.rate i) * (-t * μ.rate i)) =
            -t * secondMoment μ := by
          dsimp [secondMoment]; rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _; ring
        _ = -M * t := by rw [heq]; ring
    have hne : -t * μ.rate k ≠ ∑ i, (μ.weight i * μ.rate i) * (-t * μ.rate i) := by
      rw [hmean]
      intro he
      apply hkr
      apply mul_left_cancel₀ (neg_ne_zero.mpr ht.ne')
      nlinarith
    have h := weighted_jensen_strict (fun i => μ.weight i * μ.rate i)
      (fun i => -t * μ.rate i)
      (fun i => mul_nonneg (μ.weight_nonneg i) (μ.rate_nonneg i)) μ.mean k
      (mul_pos hkw (hp k hkw)) hne
    simpa only [hmean, tiltedSlope] using h

/-- `prop:envelope` Strict upper bound for positive rates. -/
theorem correlation_upper_strict (μ : RateLaw ι) (hp : Positive μ) {M t : ℝ}
    (hM : 1 < M) (h2 : secondMoment μ ≤ M) (ht : 0 < t) :
    correlation μ t < upperEnvelope M t := by
  have hM0 : M ≠ 0 := by linarith
  let f : ℝ → ℝ := correlation μ - upperEnvelope M
  have hd : ∀ u, HasDerivAt f (-tiltedSlope μ u + Real.exp (-M * u)) u := by
    intro u
    have h : HasDerivAt f (-tiltedSlope μ u - -Real.exp (-M * u)) u :=
      (hasDerivAt_correlation μ u).sub (hasDerivAt_upper hM0 u)
    simpa only [sub_neg_eq_add] using h
  have ha : StrictAntiOn f (Ici 0) := by
    apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0)
      (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).hasDerivWithinAt)
    intro u hu
    have hu0 : 0 < u := by simpa only [interior_Ici, mem_Ioi] using hu
    linarith [slope_lower_strict μ hp hM h2 hu0]
  have h := ha (self_mem_Ici (a := (0 : ℝ))) ht.le ht
  have hz : f 0 = 0 := by simp [f, correlation_zero, upperEnvelope]
  rw [hz] at h
  dsimp [f] at h
  linarith

lemma correlation_drop (μ : RateLaw ι) {M s t : ℝ}
    (h2 : secondMoment μ ≤ M) (hs : 0 ≤ s) (hst : s ≤ t) :
    (t - s) * Real.exp (-M * t) ≤ correlation μ s - correlation μ t := by
  have hpoint : ∀ i,
      (t - s) * (μ.rate i * Real.exp (-t * μ.rate i)) ≤
        Real.exp (-s * μ.rate i) - Real.exp (-t * μ.rate i) := by
    intro i
    have h := exp_tangent (-t * μ.rate i) (-s * μ.rate i)
    nlinarith
  have hsum : (t - s) * tiltedSlope μ t ≤ correlation μ s - correlation μ t := by
    calc
      (t - s) * tiltedSlope μ t =
          ∑ i, μ.weight i * ((t - s) * (μ.rate i * Real.exp (-t * μ.rate i))) := by
        dsimp [tiltedSlope]; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; ring
      _ ≤ ∑ i, μ.weight i * (Real.exp (-s * μ.rate i) - Real.exp (-t * μ.rate i)) := by
        exact Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hpoint i) (μ.weight_nonneg i)
      _ = correlation μ s - correlation μ t := by
        simp [correlation, mul_sub, Finset.sum_sub_distrib]
  exact (mul_le_mul_of_nonneg_left (slope_lower μ h2 (hs.trans hst))
    (sub_nonneg.mpr hst)).trans hsum

/-- `thm:conditioning` Inverse error on a bounded time horizon. -/
theorem inverse_error_bound (μ : RateLaw ι) {M T s t : ℝ}
    (hM : 1 ≤ M) (h2 : secondMoment μ ≤ M)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    |s - t| ≤ Real.exp (M * T) * |correlation μ s - correlation μ t| := by
  have one_order : ∀ a b : ℝ, a ∈ Icc 0 T → b ∈ Icc 0 T → a ≤ b →
      b - a ≤ Real.exp (M * T) * (correlation μ a - correlation μ b) := by
    intro a b ha hb hab
    have hdrop := correlation_drop μ h2 ha.1 hab
    have hexp : Real.exp (-M * T) ≤ Real.exp (-M * b) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hb.2 (le_trans zero_le_one hM)]
    have hlow : (b - a) * Real.exp (-M * T) ≤ correlation μ a - correlation μ b :=
      (mul_le_mul_of_nonneg_left hexp (sub_nonneg.mpr hab)).trans hdrop
    have h := mul_le_mul_of_nonneg_left hlow (Real.exp_nonneg (M * T))
    have hinv : Real.exp (M * T) * Real.exp (-M * T) = 1 := by
      rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
    have hcancel : Real.exp (M * T) * ((b - a) * Real.exp (-M * T)) = b - a := by
      calc
        _ = (b - a) * (Real.exp (M * T) * Real.exp (-M * T)) := by ring
        _ = b - a := by rw [hinv]; ring
    rw [hcancel] at h
    exact h
  rcases le_total s t with hst | hts
  · have h := one_order s t hs ht hst
    rw [abs_of_nonpos (sub_nonpos.mpr hst)]
    calc
      -(s - t) ≤ Real.exp (M * T) * (correlation μ s - correlation μ t) := by linarith
      _ ≤ Real.exp (M * T) * |correlation μ s - correlation μ t| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_nonneg _)
  · have h := one_order t s ht hs hts
    rw [abs_of_nonneg (sub_nonneg.mpr hts)]
    calc
      s - t ≤ Real.exp (M * T) * (correlation μ t - correlation μ s) := h
      _ ≤ Real.exp (M * T) * |correlation μ s - correlation μ t| := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        exact (by simpa [neg_sub] using neg_le_abs (correlation μ s - correlation μ t))

end RateMoment
