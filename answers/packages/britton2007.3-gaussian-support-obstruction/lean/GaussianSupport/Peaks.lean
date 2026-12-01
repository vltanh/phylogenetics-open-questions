import GaussianSupport.Defs

noncomputable section

namespace GaussianSupport

/-- A weighted log inequality proves the profile bounds without numerical optimization. -/
theorem weighted_peak_le (r s : ℕ) (u v p q : ℝ)
    (hu : 0 < u) (hv : 0 < v) (hp : 0 < p) (hq : 0 < q)
    (hbalance : (r : ℝ) * (u / p - 1) + (s : ℝ) * (v / q - 1) = 0) :
    u ^ r * v ^ s ≤ p ^ r * q ^ s := by
  have hu' := Real.log_le_sub_one_of_pos (div_pos hu hp)
  have hv' := Real.log_le_sub_one_of_pos (div_pos hv hq)
  have hr := mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
  have hs := mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg s : (0 : ℝ) ≤ s)
  have hsum : (r : ℝ) * Real.log (u / p) + (s : ℝ) * Real.log (v / q) ≤ 0 := by
    linarith
  rw [Real.log_div (ne_of_gt hu) (ne_of_gt hp),
      Real.log_div (ne_of_gt hv) (ne_of_gt hq)] at hsum
  apply (Real.log_le_log_iff (mul_pos (pow_pos hu r) (pow_pos hv s))
    (mul_pos (pow_pos hp r) (pow_pos hq s))).mp
  rw [Real.log_mul (ne_of_gt (pow_pos hu r)) (ne_of_gt (pow_pos hv s)),
      Real.log_mul (ne_of_gt (pow_pos hp r)) (ne_of_gt (pow_pos hq s)),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
  linarith

theorem weighted_peak_lt (r s : ℕ) (u v p q : ℝ)
    (hrpos : 0 < r) (hu : 0 < u) (hv : 0 < v) (hp : 0 < p) (hq : 0 < q)
    (hbalance : (r : ℝ) * (u / p - 1) + (s : ℝ) * (v / q - 1) = 0)
    (hne : u ≠ p) : u ^ r * v ^ s < p ^ r * q ^ s := by
  have hquot : u / p ≠ 1 := by
    intro h
    have h' := (div_eq_iff (ne_of_gt hp)).mp h
    exact hne (by simpa using h')
  have hu' := Real.log_lt_sub_one_of_pos (div_pos hu hp) hquot
  have hv' := Real.log_le_sub_one_of_pos (div_pos hv hq)
  have hr := mul_lt_mul_of_pos_left hu' (Nat.cast_pos.mpr hrpos : (0 : ℝ) < r)
  have hs := mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg s : (0 : ℝ) ≤ s)
  have hsum : (r : ℝ) * Real.log (u / p) + (s : ℝ) * Real.log (v / q) < 0 := by
    linarith
  rw [Real.log_div (ne_of_gt hu) (ne_of_gt hp),
      Real.log_div (ne_of_gt hv) (ne_of_gt hq)] at hsum
  apply (Real.log_lt_log_iff (mul_pos (pow_pos hu r) (pow_pos hv s))
    (mul_pos (pow_pos hp r) (pow_pos hq s))).mp
  rw [Real.log_mul (ne_of_gt (pow_pos hu r)) (ne_of_gt (pow_pos hv s)),
      Real.log_mul (ne_of_gt (pow_pos hp r)) (ne_of_gt (pow_pos hq s)),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
  linarith

theorem likelihood₀_le (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    likelihood₀ x ≤ peak₀ := by
  have hu : 0 < 9 + 5 * x := by linarith [hx.1]
  have hv : 0 < 9 - 5 * x := by linarith [hx.2]
  have h := weighted_peak_le 10 8 (9 + 5 * x) (9 - 5 * x) 10 8
    hu hv (by norm_num) (by norm_num) (by norm_num; ring)
  have h' := mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ 4 ^ 8 by positivity)
  norm_num [likelihood₀, peak₀] at h' ⊢
  exact h'

theorem likelihood₁_le (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    likelihood₁ x ≤ peak₁ := by
  have hu : 0 < 9 + 5 * x := by linarith [hx.1]
  have hv : 0 < 9 - 5 * x := by linarith [hx.2]
  have h := weighted_peak_le 10 4 (9 + 5 * x) (9 - 5 * x) (90 / 7) (36 / 7)
    hu hv (by norm_num) (by norm_num) (by norm_num; ring)
  have h' := mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ 4 ^ 12 by positivity)
  norm_num [likelihood₁, peak₁] at h' ⊢
  exact h'

theorem likelihood₀_eq_iff (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    likelihood₀ x = peak₀ ↔ x = 1 / 5 := by
  constructor
  · intro heq
    by_contra hne
    have h := weighted_peak_lt 10 8 (9 + 5 * x) (9 - 5 * x) 10 8
      (by norm_num) (by linarith [hx.1]) (by linarith [hx.2])
      (by norm_num) (by norm_num) (by norm_num; ring) (by intro h; apply hne; linarith)
    have h' := mul_lt_mul_of_pos_right h (show (0 : ℝ) < 4 ^ 8 by positivity)
    norm_num [likelihood₀, peak₀] at h' heq
    linarith
  · intro h; subst x; norm_num [likelihood₀, peak₀]

theorem likelihood₁_eq_iff (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    likelihood₁ x = peak₁ ↔ x = 27 / 35 := by
  constructor
  · intro heq
    by_contra hne
    have h := weighted_peak_lt 10 4 (9 + 5 * x) (9 - 5 * x) (90 / 7) (36 / 7)
      (by norm_num) (by linarith [hx.1]) (by linarith [hx.2])
      (by norm_num) (by norm_num) (by norm_num; ring) (by intro h; apply hne; linarith)
    have h' := mul_lt_mul_of_pos_right h (show (0 : ℝ) < 4 ^ 12 by positivity)
    norm_num [likelihood₁, peak₁] at h' heq
    linarith
  · intro h; subst x; norm_num [likelihood₁, peak₁]

theorem profile_maxima (t : Topology) :
    mode t ∈ Set.Ioo (0 : ℝ) 1 ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, likelihood t x ≤ peak t) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, likelihood t x = peak t ↔ x = mode t) := by
  fin_cases t
  · change (1 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, likelihood₀ x ≤ peak₀) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, likelihood₀ x = peak₀ ↔ x = 1 / 5)
    exact ⟨by norm_num, likelihood₀_le, likelihood₀_eq_iff⟩
  · change (27 / 35 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, likelihood₁ x ≤ peak₁) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, likelihood₁ x = peak₁ ↔ x = 27 / 35)
    exact ⟨by norm_num, likelihood₁_le, likelihood₁_eq_iff⟩
  · change (27 / 35 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, likelihood₁ x ≤ peak₁) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, likelihood₁ x = peak₁ ↔ x = 27 / 35)
    exact ⟨by norm_num, likelihood₁_le, likelihood₁_eq_iff⟩

end GaussianSupport
