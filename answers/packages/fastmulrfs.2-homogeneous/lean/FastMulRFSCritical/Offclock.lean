module
public import FastMulRFSCritical.Defs

@[expose] public noncomputable section

namespace FastMulRFSCritical

theorem offclock_positions (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    let d := (n : ℝ) - k
    let gain := d * (1 - k * (2 / (k * ((k : ℝ) + 1))) +
      (d - 1) * (2 / (3 * ((k : ℝ) + 1)) - 2 / (((k : ℝ) + 1) * (k + 2))))
    (k = 1 → gain = 0) ∧ (2 ≤ k → d / 3 ≤ gain) := by
  intro d gain
  constructor
  · intro he
    subst k
    norm_num [gain, d]
  intro hk2
  rcases hkn.eq_or_lt with rfl | hn
  · simp [gain, d]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have htwo : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hn1 : (k : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have hd : 1 ≤ d := by dsimp [d]; linarith
  have hcoeff : (1 : ℝ) / 3 ≤ 1 - k * (2 / (k * ((k : ℝ) + 1))) := by
    field_simp
    linarith
  have hdiff : 0 ≤ 2 / (3 * ((k : ℝ) + 1)) - 2 / (((k : ℝ) + 1) * (k + 2)) := by
    field_simp
    linarith
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left
    (hcoeff.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hd) hdiff)))
    (by linarith : 0 ≤ d)

theorem offclock_retention (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (n k : ℕ) (hkn : k ≤ n) :
    p ^ 2 * ((n : ℝ) - k) / 3 - 2 / 3 * p ^ 3 * n ^ 2 ≤
      p ^ 2 * (1 - p) ^ (2 * n - 2) * ((n : ℝ) - k) / 3 := by
  have hnk : 0 ≤ (n : ℝ) - k := sub_nonneg.mpr (by exact_mod_cast hkn)
  have hm : ((2 * n - 2 : ℕ) : ℝ) ≤ 2 * n := by
    exact_mod_cast (Nat.sub_le (2 * n) 2)
  have hpow : 1 - 2 * n * p ≤ (1 - p) ^ (2 * n - 2) := by
    have h := one_add_mul_le_pow (show -2 ≤ -p by linarith) (2 * n - 2)
    rw [← sub_eq_add_neg] at h
    nlinarith only [h, mul_le_mul_of_nonneg_right hm hp]
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow (sq_nonneg p)) hnk
  linarith only [hmul, show 0 ≤ p ^ 3 * n * k by positivity]

theorem offclock_lower :
    let p := (1 : ℝ) / 10 ^ 4
    let η := (1 : ℝ) / 10 ^ 12
    let main := (1 / 2 - 1 / 18 - 2 / 27 : ℝ) / 3 - 1 / 18
    main = 11 / 162 ∧
    p ^ 2 * main - 2 / 3 * p ^ 3 * 9 - p ^ 3 * 121 - 4 * η =
      p ^ 2 * (11 / 162 - 127 * p) - 4 * η ∧
    5 / 10 ^ 10 < p ^ 2 * (11 / 162 - 127 * p) - 4 * η := by
  norm_num

end FastMulRFSCritical
