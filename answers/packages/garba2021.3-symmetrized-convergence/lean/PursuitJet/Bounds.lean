import PursuitJet.Defs

namespace PursuitJet

@[simp] theorem rapid_zero : rapid 0 = 0 := by simp [rapid]
@[simp] theorem normal_zero : normal 0 = 0 := by simp [normal]
@[simp] theorem coefficient_zero : coefficient 0 = 1 := by norm_num [coefficient]
@[simp] theorem pursuit_zero_left (b : ℝ) : pursuit 0 b = rapid b := by
  simp [pursuit]
theorem pursuit_zero_right (b : ℝ) :
    pursuit b 0 = -(1 - b ^ 2) / (1 + b ^ 2) * (rapid b + b * normal b) := by
  simp only [pursuit, rapid_zero, normal_zero, coefficient]
  ring

/-- Lemma 2.1(a): elementary logarithm lower bound. -/
theorem rapid_ge {b : ℝ} (hb : 0 ≤ b) (hb1 : b < 1) : b ≤ rapid b := by
  simpa [rapid] using Real.sum_range_le_log_div hb hb1 1

theorem velocity_pos {b : ℝ} (hb : 0 < b) (hb1 : b < 1) : 0 < velocity b :=
  lt_of_lt_of_le hb (rapid_ge hb.le hb1)

/-- Lemma 2.1(b): the normal logarithmic coordinate is quadratically bounded. -/
theorem normal_bounds {b : ℝ} (hb : 0 ≤ b) (hb4 : b ≤ 1 / 4) :
    0 ≤ normal b ∧ normal b ≤ b ^ 2 := by
  have hb2 : b ^ 2 ≤ 1 / 16 := by nlinarith
  have hd : 0 < 1 - b ^ 2 := by linarith
  have hlog : Real.log (1 - b ^ 2) ≤ 0 :=
    Real.log_nonpos hd.le (by nlinarith [sq_nonneg b])
  constructor
  · dsimp [normal]
    nlinarith
  · have hlo := Real.one_sub_inv_le_log_of_pos hd
    have hc : normal b ≤ b ^ 2 / (2 * (1 - b ^ 2)) := by
      dsimp [normal]
      have hid : 1 - (1 - b ^ 2)⁻¹ = -b ^ 2 / (1 - b ^ 2) := by
        field_simp [ne_of_gt hd]
        <;> ring
      rw [hid] at hlo
      have hm := mul_le_mul_of_nonpos_left hlo (show -(1 / 2 : ℝ) ≤ 0 by norm_num)
      convert hm using 1 <;> field_simp [hd.ne'] <;> ring
    apply hc.trans
    apply (div_le_iff₀ (by positivity : 0 < 2 * (1 - b ^ 2))).2
    nlinarith [sq_nonneg b, mul_nonneg (sq_nonneg b) (show 0 ≤ 1 - 2 * b ^ 2 by linarith)]

theorem ratio_identity {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    1 + ratio b =
      (rapid b * b ^ 2 + normal b * (rapid b * (1 + b ^ 2) - b)) /
        (rapid b * (1 + b ^ 2)) := by
  have ha : rapid b ≠ 0 := ne_of_gt (velocity_pos hb hb1)
  have hd : 1 + b ^ 2 ≠ 0 := ne_of_gt (by positivity)
  dsimp [ratio, acceleration, velocity]
  field_simp [ha, hd]
  <;> ring

/-- Theorem 2.2: a uniform interval, valid arbitrarily close to zero. -/
theorem ratio_bounds {b : ℝ} (hb : 0 < b) (hb4 : b ≤ 1 / 4) :
    b ^ 2 / 2 < 1 + ratio b ∧ 1 + ratio b < 2 * b ^ 2 := by
  have hb1 : b < 1 := by linarith
  have ha := rapid_ge hb.le hb1
  have hap : 0 < rapid b := lt_of_lt_of_le hb ha
  obtain ⟨hc0, hc⟩ := normal_bounds hb.le hb4
  have hd : 0 < 1 + b ^ 2 := by positivity
  have hD : 0 < rapid b * (1 + b ^ 2) := mul_pos hap hd
  have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
  have hb2lt : b ^ 2 < 1 := by nlinarith
  rw [ratio_identity hb hb1]
  constructor
  · apply (lt_div_iff₀ hD).2
    have hterm : 0 ≤ normal b * (rapid b * (1 + b ^ 2) - b) := by
      apply mul_nonneg hc0
      nlinarith [mul_nonneg hap.le (sq_nonneg b)]
    have hstrict : 0 < rapid b * b ^ 2 * (1 - b ^ 2) := by positivity
    nlinarith
  · apply (div_lt_iff₀ hD).2
    have hcb : 0 ≤ normal b * b := mul_nonneg hc0 hb.le
    have hcD : normal b * (rapid b * (1 + b ^ 2)) ≤
        b ^ 2 * (rapid b * (1 + b ^ 2)) := mul_le_mul_of_nonneg_right hc hD.le
    have hstrict : 0 < rapid b * b ^ 4 := by positivity
    nlinarith

/-- Theorem 2.3(a): the two components have distinct acceleration/speed ratios. -/
theorem ratio_strict {t : ℝ} (ht : 0 < t) (ht8 : t ≤ 1 / 8) :
    ratio t < ratio (2 * t) := by
  have h1 := ratio_bounds ht (show t ≤ 1 / 4 by linarith)
  have h2 := ratio_bounds (show 0 < 2 * t by positivity)
    (show 2 * t ≤ 1 / 4 by linarith)
  nlinarith [h1.2, h2.1]

/-- Theorem 2.3(b): the pursuit jet is curved in product arclength coordinates. -/
theorem wedge_pos {t : ℝ} (ht : 0 < t) (ht8 : t ≤ 1 / 8) :
    0 < wedge t (2 * t) := by
  have hv1 := velocity_pos ht (show t < 1 by linarith)
  have hv2 := velocity_pos (show 0 < 2 * t by positivity) (show 2 * t < 1 by linarith)
  have hratio := ratio_strict ht ht8
  change acceleration t / velocity t < acceleration (2 * t) / velocity (2 * t) at hratio
  have hcross := (div_lt_div_iff₀ hv1 hv2).mp hratio
  dsimp [wedge]
  nlinarith

/-- Theorem 2.3(c): no change of speed makes this a straight two-component jet. -/
theorem not_collinear {t : ℝ} (ht : 0 < t) (ht8 : t ≤ 1 / 8) :
    ¬ CollinearJet (velocity t) (velocity (2 * t))
      (acceleration t) (acceleration (2 * t)) := by
  intro h
  obtain ⟨k, h1, h2⟩ := h
  have hp := wedge_pos ht ht8
  dsimp [wedge] at hp
  rw [h1, h2] at hp
  nlinarith

@[simp] theorem christoffel_zero : christoffel 0 = 0 := by simp [christoffel]
@[simp] theorem covariantAcceleration_zero (v a : ℝ) :
    covariantAcceleration 0 v a = a := by simp [covariantAcceleration]

/-- Corollary 2.4: the same obstruction uses the actual product-metric connection. -/
theorem not_covariant_collinear {t : ℝ} (ht : 0 < t) (ht8 : t ≤ 1 / 8) :
    ¬ CollinearJet (velocity t) (velocity (2 * t))
      (covariantAcceleration 0 (velocity t) (acceleration t))
      (covariantAcceleration 0 (velocity (2 * t)) (acceleration (2 * t))) := by
  simpa using not_collinear ht ht8

/-- Corollary 2.5: a common smooth clock cannot remove the obstruction. -/
theorem clock_wedge_pos {t s q : ℝ} (ht : 0 < t) (ht8 : t ≤ 1 / 8)
    (hs : 0 < s) :
    0 < (s * velocity t) * (s ^ 2 * acceleration (2 * t) + q * velocity (2 * t)) -
      (s * velocity (2 * t)) * (s ^ 2 * acceleration t + q * velocity t) := by
  have hw := wedge_pos ht ht8
  have hp : 0 < s ^ 3 * wedge t (2 * t) := mul_pos (pow_pos hs 3) hw
  convert hp using 1 <;> dsimp [wedge] <;> ring

end PursuitJet
