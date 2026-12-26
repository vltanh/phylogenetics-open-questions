import SupertreeRate.Defs

noncomputable section
namespace SupertreeRate

theorem kl_kernel_nonneg (z : ℝ) : 0 ≤ klKernel z := by
  have := Real.add_one_le_exp z
  dsimp [klKernel]
  linarith

theorem hell_kernel_le_kl (z : ℝ) : hellKernel z ≤ klKernel z := by
  have hs : Real.exp (z / 2) ^ 2 = Real.exp z := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have := Real.add_one_le_exp (z / 2)
  dsimp [hellKernel, klKernel]
  nlinarith

theorem hell_kernel_separated (z delta : ℝ) (hdelta : 0 ≤ delta) (hdelta1 : delta ≤ 1)
    (hz : delta ≤ z ∨ z ≤ -delta) : delta ^ 2 / 16 ≤ hellKernel z := by
  rcases hz with hz | hz
  · have he := Real.add_one_le_exp (z / 2)
    have hdiff : delta / 4 ≤ Real.exp (z / 2) - 1 := by linarith
    have hs := (sq_le_sq₀ (show 0 ≤ delta / 4 by positivity)
      (show 0 ≤ Real.exp (z / 2) - 1 by linarith)).2 hdiff
    dsimp [hellKernel]
    nlinarith
  · have he := Real.add_one_le_exp (-(z / 2))
    have hepos := Real.exp_pos (z / 2)
    have hm := mul_le_mul_of_nonneg_left he hepos.le
    have hcancel : Real.exp (z / 2) * Real.exp (-(z / 2)) = 1 := by
      rw [← Real.exp_add]
      simp
    rw [hcancel] at hm
    have hzmul := mul_le_mul_of_nonneg_left (show 1 + delta / 2 ≤ 1 - z / 2 by linarith)
      hepos.le
    have hprod : Real.exp (z / 2) * (1 + delta / 2) ≤ 1 := by nlinarith
    have htarget : 1 ≤ (1 - delta / 4) * (1 + delta / 2) := by
      nlinarith [mul_nonneg hdelta (sub_nonneg.mpr hdelta1)]
    have hdiff : delta / 4 ≤ 1 - Real.exp (z / 2) := by
      have hh := (mul_le_mul_iff_left₀ (show 0 < 1 + delta / 2 by positivity)).mp
        (hprod.trans htarget)
      linarith
    have hs := (sq_le_sq₀ (show 0 ≤ delta / 4 by positivity)
      (show 0 ≤ 1 - Real.exp (z / 2) by linarith)).2 hdiff
    dsimp [hellKernel]
    nlinarith

theorem exp_deviation_bound (z B : ℝ) (hB : 0 ≤ B) (hz : |z| ≤ B) :
    |Real.exp z - 1| ≤ B * Real.exp B := by
  have hzlo := (abs_le.mp hz).1
  have hzhi := (abs_le.mp hz).2
  have hBexp : 1 ≤ Real.exp B := by simpa using Real.exp_le_exp.mpr hB
  by_cases hz0 : 0 ≤ z
  · have he := Real.add_one_le_exp (-z)
    have hepos := Real.exp_pos z
    have hm := mul_le_mul_of_nonneg_left he hepos.le
    have hc : Real.exp z * Real.exp (-z) = 1 := by rw [← Real.exp_add]; simp
    rw [hc] at hm
    have hez : 1 ≤ Real.exp z := by simpa using Real.exp_le_exp.mpr hz0
    have hze := mul_le_mul hzhi (Real.exp_le_exp.mpr hzhi) hepos.le hB
    rw [abs_of_nonneg (by linarith : 0 ≤ Real.exp z - 1)]
    nlinarith
  · have he := Real.add_one_le_exp z
    have hez : Real.exp z ≤ 1 := by simpa using Real.exp_le_exp.mpr (le_of_not_ge hz0)
    have hBe := mul_le_mul_of_nonneg_left hBexp hB
    rw [abs_of_nonpos (by linarith : Real.exp z - 1 ≤ 0)]
    linarith

theorem kl_kernel_upper (z B : ℝ) (hB : 0 ≤ B) (hz : |z| ≤ B) :
    klKernel z ≤ B ^ 2 * Real.exp B := by
  have he := Real.add_one_le_exp (-z)
  have hm := mul_le_mul_of_nonneg_left he (Real.exp_pos z).le
  have hc : Real.exp z * Real.exp (-z) = 1 := by rw [← Real.exp_add]; simp
  rw [hc] at hm
  have hkernel : klKernel z ≤ z * (Real.exp z - 1) := by
    dsimp [klKernel]
    nlinarith
  calc
    klKernel z ≤ z * (Real.exp z - 1) := hkernel
    _ ≤ |z * (Real.exp z - 1)| := le_abs_self _
    _ = |z| * |Real.exp z - 1| := abs_mul _ _
    _ ≤ B * (B * Real.exp B) :=
      mul_le_mul hz (exp_deviation_bound z B hB hz) (abs_nonneg _) hB
    _ = B ^ 2 * Real.exp B := by ring

theorem sqrt_density_identity (p z : ℝ) (hp : 0 ≤ p) :
    (Real.sqrt (p * Real.exp z) - Real.sqrt p) ^ 2 = p * hellKernel z := by
  rw [Real.sqrt_mul hp, ← Real.exp_half]
  dsimp [hellKernel]
  calc
    (Real.sqrt p * Real.exp (z / 2) - Real.sqrt p) ^ 2 =
        (Real.sqrt p) ^ 2 * (Real.exp (z / 2) - 1) ^ 2 := by ring
    _ = p * (Real.exp (z / 2) - 1) ^ 2 := by rw [Real.sq_sqrt hp]

theorem density_log (A beta r : ℝ) (hA : 0 < A) :
    Real.log (density A beta r) = Real.log A - beta * r := by
  rw [density, Real.log_mul hA.ne' (Real.exp_ne_zero _), Real.log_exp]
  ring

theorem density_log_ratio (A B beta d0 d1 : ℝ) (hA : 0 < A) (hB : 0 < B) :
    Real.log (density A beta d0 / density B beta d1) =
      -logRatio (Real.log B - Real.log A) beta d0 d1 := by
  have hp : density A beta d0 ≠ 0 := by dsimp [density]; positivity
  have hq : density B beta d1 ≠ 0 := by dsimp [density]; positivity
  rw [Real.log_div hp hq, density_log A beta d0 hA, density_log B beta d1 hB]
  dsimp [logRatio]
  ring

theorem density_ratio (A B beta d0 d1 : ℝ) (hA : 0 < A) (hB : 0 < B) :
    density B beta d1 = density A beta d0 *
      Real.exp (logRatio (Real.log B - Real.log A) beta d0 d1) := by
  have he : Real.exp (Real.log B - Real.log A) = B / A := by
    rw [Real.exp_sub, Real.exp_log hB, Real.exp_log hA]
  symm
  calc
    density A beta d0 * Real.exp (logRatio (Real.log B - Real.log A) beta d0 d1) =
        A * Real.exp ((Real.log B - Real.log A) + (-beta * d1)) := by
      dsimp [density, logRatio]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ = A * ((B / A) * Real.exp (-beta * d1)) := by rw [Real.exp_add, he]
    _ = density B beta d1 := by dsimp [density]; field_simp [hA.ne']

theorem density_hellinger_identity (A B beta d0 d1 : ℝ) (hA : 0 < A) (hB : 0 < B) :
    (Real.sqrt (density B beta d1) - Real.sqrt (density A beta d0)) ^ 2 =
      density A beta d0 * hellKernel
        (logRatio (Real.log B - Real.log A) beta d0 d1) := by
  rw [density_ratio A B beta d0 d1 hA hB]
  exact sqrt_density_identity _ _ (by dsimp [density]; positivity)

end SupertreeRate
