import CompleteHistory.Defs

/-!
Exact scalar bounds for complete-history accuracy.

This is a source-reviewed proof draft. No compilation or kernel replay has been
performed. The probability-to-recurrence bridge is proved in the other modules;
this file works with precisely the recurrence in `CompleteHistory.Defs`.
-/

namespace CompleteHistory

noncomputable section

private theorem a_nonnegative (p : ℝ) : 0 ≤ coeffA p := by
  exact sq_nonneg (1 - p)

private theorem b_nonnegative (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ coeffB p := by
  unfold coeffB
  exact mul_nonneg (mul_nonneg (by norm_num) hp)
    (pow_nonneg (by linarith) 3)

/-- The explicitly defined positive characteristic root satisfies its equation. -/
theorem root_characteristic (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    root p ^ 2 = coeffA p * root p + coeffB p := by
  have hb := b_nonnegative p hp (by linarith)
  have hd : 0 ≤ coeffA p ^ 2 + 4 * coeffB p := by positivity
  have hs := Real.sq_sqrt hd
  unfold root
  nlinarith [hs]

private theorem a_le_root (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    coeffA p ≤ root p := by
  have hb := b_nonnegative p hp (by linarith)
  have hs : coeffA p ≤ Real.sqrt (coeffA p ^ 2 + 4 * coeffB p) :=
    Real.le_sqrt_of_sq_le (by linarith)
  unfold root
  linarith

private theorem quadratic_lower (a b r z : ℝ)
    (hr : r ^ 2 = a * r + b) (har : a ≤ r) (hz : 0 < z)
    (hf : z ^ 2 - a * z - b ≤ 0) : z ≤ r := by
  by_contra h
  have hzr : r < z := lt_of_not_ge h
  have hpositive : 0 < (z - r) * (z + r - a) :=
    mul_pos (sub_pos.mpr hzr) (by linarith)
  nlinarith [hpositive]

private theorem quadratic_upper (a b r z : ℝ)
    (hr : r ^ 2 = a * r + b) (har : a ≤ r) (hz : 0 < z)
    (hf : 0 ≤ z ^ 2 - a * z - b) : r ≤ z := by
  by_contra h
  have hzr : z < r := lt_of_not_ge h
  have hpositive : 0 < (r - z) * (r + z - a) :=
    mul_pos (sub_pos.mpr hzr) (by linarith)
  nlinarith [hpositive]

/-- Uniform bounds throughout the homogeneous CFN parameter range. -/
theorem root_bounds (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    1 - p ≤ root p ∧ root p ≤ 1 := by
  have hr := root_characteristic p hp hp1
  have har := a_le_root p hp hp1
  constructor
  · apply quadratic_lower (coeffA p) (coeffB p) (root p) (1 - p)
      hr har (by linarith)
    calc
      (1 - p) ^ 2 - coeffA p * (1 - p) - coeffB p =
          p * (1 - p) ^ 2 * (2 * p - 1) := by
            simp only [coeffA, coeffB]
            ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hp (sq_nonneg (1 - p))) (by linarith)
  · apply quadratic_upper (coeffA p) (coeffB p) (root p) 1
      hr har (by norm_num)
    have hf : 0 ≤ 5 - 6 * p + 2 * p ^ 2 := by nlinarith [sq_nonneg p]
    calc
      0 ≤ p ^ 2 * (5 - 6 * p + 2 * p ^ 2) := mul_nonneg (sq_nonneg p) hf
      _ = 1 ^ 2 - coeffA p * 1 - coeffB p := by
        simp only [coeffA, coeffB]
        ring

theorem root_positive (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    0 < root p := by
  have h := (root_bounds p hp hp1).1
  linarith

/-- Exact gap identity, including both endpoints of the CFN range. -/
theorem root_gap_identity (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    (1 - root p) * (1 + root p - coeffA p) =
      p ^ 2 * (5 - 6 * p + 2 * p ^ 2) := by
  have hr := root_characteristic p hp hp1
  simp only [coeffA, coeffB] at hr ⊢
  nlinarith [hr]

/-- Every fixed positive edge-flip probability has a strictly subunit root. -/
theorem root_lt_one (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1 / 2) :
    root p < 1 := by
  have hr := root_characteristic p hp.le hp1
  have hb := (root_bounds p hp.le hp1).2
  have hf : 0 < 5 - 6 * p + 2 * p ^ 2 := by nlinarith [sq_nonneg p]
  have hgap : 0 < p ^ 2 * (5 - 6 * p + 2 * p ^ 2) :=
    mul_pos (pow_pos hp 2) hf
  have hi := root_gap_identity p hp.le hp1
  by_contra h
  have heq : root p = 1 := le_antisymm hb (le_of_not_gt h)
  rw [heq] at hi
  nlinarith

/-- A global quadratic gap, with no small-p hypothesis. -/
theorem root_global_gap (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    (5 / 4) * p ^ 2 ≤ 1 - root p ∧ 1 - root p ≤ 5 * p ^ 2 := by
  have hr := root_bounds p hp hp1
  have ha := a_nonnegative p
  have har := a_le_root p hp hp1
  have hgap : 0 ≤ 1 - root p := by linarith [hr.2]
  have hdenL : 1 ≤ 1 + root p - coeffA p := by linarith
  have hdenU : 1 + root p - coeffA p ≤ 2 := by linarith [hr.2]
  have hnumL : 5 / 2 ≤ 5 - 6 * p + 2 * p ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 / 2 - p by linarith)
      (show 0 ≤ 5 - 2 * p by linarith)]
  have hnumU : 5 - 6 * p + 2 * p ^ 2 ≤ 5 := by
    nlinarith [mul_nonneg hp (show 0 ≤ 3 - p by linarith)]
  have hnL := mul_le_mul_of_nonneg_left hnumL (sq_nonneg p)
  have hnU := mul_le_mul_of_nonneg_left hnumU (sq_nonneg p)
  have hdL := mul_le_mul_of_nonneg_left hdenL hgap
  have hdU := mul_le_mul_of_nonneg_left hdenU hgap
  have hi := root_gap_identity p hp hp1
  constructor <;> nlinarith

private theorem characteristic_power (p : ℝ) (hp : 0 ≤ p)
    (hp1 : p ≤ 1 / 2) (k : ℕ) :
    coeffA p * root p ^ (k + 1) + coeffB p * root p ^ k =
      root p ^ (k + 2) := by
  calc
    coeffA p * root p ^ (k + 1) + coeffB p * root p ^ k =
        root p ^ k * (coeffA p * root p + coeffB p) := by
          rw [pow_succ]
          ring
    _ = root p ^ k * root p ^ 2 := by
      rw [root_characteristic p hp hp1]
    _ = root p ^ (k + 2) := (pow_add (root p) k 2).symm

/-- The full recurrence lies between two constant multiples of its dominant root. -/
theorem accuracy_bounds (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) (k : ℕ) :
    (1 - p) * root p ^ k ≤ accuracy p k ∧ accuracy p k ≤ root p ^ k := by
  have ha := a_nonnegative p
  have hb := b_nonnegative p hp (by linarith)
  have hr := root_bounds p hp hp1
  have hc : 0 ≤ 1 - p := by linarith
  induction k using Nat.twoStepInduction with
  | zero =>
      simp only [accuracy, pow_zero, mul_one]
      constructor <;> linarith
  | one =>
      simp only [accuracy, pow_one]
      constructor
      · simpa only [mul_one] using mul_le_mul_of_nonneg_left hr.2 hc
      · exact hr.1
  | more k hk hk1 =>
      constructor
      · calc
          (1 - p) * root p ^ (k + 2) =
              coeffA p * ((1 - p) * root p ^ (k + 1)) +
              coeffB p * ((1 - p) * root p ^ k) := by
                rw [← characteristic_power p hp hp1 k]
                ring
          _ ≤ coeffA p * accuracy p (k + 1) + coeffB p * accuracy p k :=
            add_le_add (mul_le_mul_of_nonneg_left hk1.1 ha)
              (mul_le_mul_of_nonneg_left hk.1 hb)
          _ = accuracy p (k + 2) := by rw [accuracy]
      · calc
          accuracy p (k + 2) =
              coeffA p * accuracy p (k + 1) + coeffB p * accuracy p k := by
                rw [accuracy]
          _ ≤ coeffA p * root p ^ (k + 1) + coeffB p * root p ^ k :=
            add_le_add (mul_le_mul_of_nonneg_left hk1.2 ha)
              (mul_le_mul_of_nonneg_left hk.2 hb)
          _ = root p ^ (k + 2) := characteristic_power p hp hp1 k

theorem accuracy_positive (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) (k : ℕ) :
    0 < accuracy p k := by
  exact lt_of_lt_of_le
    (mul_pos (by linarith) (pow_pos (root_positive p hp hp1) k))
    (accuracy_bounds p hp hp1 k).1

/-- Exact polynomial certificates locate the root to third order. -/
theorem root_quadratic_bounds (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 10) :
    1 - 5 * p ^ 2 ≤ root p ∧ root p ≤ 1 - 5 * p ^ 2 + 16 * p ^ 3 := by
  have hpHalf : p ≤ 1 / 2 := by linarith
  have hr := root_characteristic p hp hpHalf
  have har := a_le_root p hp hpHalf
  have hs : 0 ≤ p * (1 / 10 - p) := mul_nonneg hp (by linarith)
  have hL : 0 < 1 - 5 * p ^ 2 := by nlinarith [hs]
  constructor
  · apply quadratic_lower (coeffA p) (coeffB p) (root p) (1 - 5 * p ^ 2)
      hr har hL
    calc
      (1 - 5 * p ^ 2) ^ 2 - coeffA p * (1 - 5 * p ^ 2) - coeffB p =
          16 * p ^ 3 * (2 * p - 1) := by
            simp only [coeffA, coeffB]
            ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  · have hU : 0 < 1 - 5 * p ^ 2 + 16 * p ^ 3 := by
      nlinarith [pow_nonneg hp 3]
    apply quadratic_upper (coeffA p) (coeffB p) (root p)
      (1 - 5 * p ^ 2 + 16 * p ^ 3) hr har hU
    have hf : 0 ≤ 16 * p ^ 2 - 11 * p + 4 := by nlinarith [sq_nonneg p]
    calc
      0 ≤ 16 * p ^ 4 * (16 * p ^ 2 - 11 * p + 4) :=
        mul_nonneg (by positivity) hf
      _ = (1 - 5 * p ^ 2 + 16 * p ^ 3) ^ 2 -
          coeffA p * (1 - 5 * p ^ 2 + 16 * p ^ 3) - coeffB p := by
        simp only [coeffA, coeffB]
        ring

/-- A quantitative estimate proved using elementary logarithm inequalities. -/
theorem root_log_error (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 10) :
    |Real.log (root p) + 5 * p ^ 2| ≤ 20 * p ^ 3 := by
  have hpHalf : p ≤ 1 / 2 := by linarith
  have hR := root_positive p hp hpHalf
  have hq := root_quadratic_bounds p hp hp1
  have hs : 0 ≤ p * (1 / 10 - p) := mul_nonneg hp (by linarith)
  have hf : 0 ≤ 4 - 5 * p - 20 * p ^ 2 := by nlinarith [hs]
  have hc : 0 ≤ 1 + 5 * p ^ 2 + 20 * p ^ 3 := by positivity
  have hcert : 0 ≤ 5 * p ^ 3 * (4 - 5 * p - 20 * p ^ 2) :=
    mul_nonneg (by positivity) hf
  have hprod : 1 ≤ (1 + 5 * p ^ 2 + 20 * p ^ 3) * root p := by
    calc
      1 ≤ (1 + 5 * p ^ 2 + 20 * p ^ 3) * (1 - 5 * p ^ 2) := by
        nlinarith [hcert]
      _ ≤ (1 + 5 * p ^ 2 + 20 * p ^ 3) * root p :=
        mul_le_mul_of_nonneg_left hq.1 hc
  have hinv : (root p)⁻¹ ≤ 1 + 5 * p ^ 2 + 20 * p ^ 3 := by
    simpa only [one_div] using (div_le_iff₀ hR).2 hprod
  have hlo := Real.one_sub_inv_le_log_of_pos hR
  have hhi := Real.log_le_sub_one_of_pos hR
  apply abs_le.mpr
  constructor
  · linarith
  · nlinarith [hq.2, pow_nonneg hp 3]

/-- The recurrence sandwich may be logged without losing its constant factors. -/
theorem accuracy_log_bounds (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) (k : ℕ) :
    Real.log (1 - p) + (k : ℝ) * Real.log (root p) ≤ Real.log (accuracy p k) ∧
      Real.log (accuracy p k) ≤ (k : ℝ) * Real.log (root p) := by
  have hc : 0 < 1 - p := by linarith
  have hR := root_positive p hp hp1
  have hpow : 0 < root p ^ k := pow_pos hR k
  have ha := accuracy_positive p hp hp1 k
  have hb := accuracy_bounds p hp hp1 k
  have hlo := Real.log_le_log (mul_pos hc hpow) hb.1
  have hhi := Real.log_le_log ha hb.2
  rw [Real.log_mul (ne_of_gt hc) (ne_of_gt hpow), Real.log_pow] at hlo
  rw [Real.log_pow] at hhi
  exact ⟨hlo, hhi⟩

/-- Uniform exponential decay bound, valid for the entire CFN range. -/
theorem accuracy_global_log_upper (p : ℝ) (hp : 0 ≤ p)
    (hp1 : p ≤ 1 / 2) (k : ℕ) :
    Real.log (accuracy p k) ≤ -(5 / 4) * (k : ℝ) * p ^ 2 := by
  have hg := (root_global_gap p hp hp1).1
  have hl := Real.log_le_sub_one_of_pos (root_positive p hp hp1)
  have hroot : Real.log (root p) ≤ -(5 / 4) * p ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hroot (Nat.cast_nonneg k : 0 ≤ (k : ℝ))
  have ha := (accuracy_log_bounds p hp hp1 k).2
  nlinarith

/-- The exponential form of `accuracy_global_log_upper`. -/
theorem accuracy_global_upper (p : ℝ) (hp : 0 ≤ p)
    (hp1 : p ≤ 1 / 2) (k : ℕ) :
    accuracy p k ≤ Real.exp (-(5 / 4) * (k : ℝ) * p ^ 2) := by
  exact (Real.log_le_iff_le_exp (accuracy_positive p hp hp1 k)).mp
    (accuracy_global_log_upper p hp hp1 k)

/-- Finite-size error bound; `k + 1` is the number of leaves. -/
theorem accuracy_log_error (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 10) (k : ℕ) :
    |Real.log (accuracy p k) + 5 * ((k : ℝ) + 1) * p ^ 2| ≤
      20 * ((k : ℝ) + 1) * p ^ 3 + 3 * p := by
  have hpHalf : p ≤ 1 / 2 := by linarith
  have hc : 0 < 1 - p := by linarith
  have hprod : 1 ≤ (1 + 2 * p) * (1 - p) := by
    nlinarith [mul_nonneg hp (show 0 ≤ 1 - 2 * p by linarith)]
  have hinv : (1 - p)⁻¹ ≤ 1 + 2 * p := by
    simpa only [one_div] using (div_le_iff₀ hc).2 hprod
  have hlog := Real.one_sub_inv_le_log_of_pos hc
  have hclog : -2 * p ≤ Real.log (1 - p) := by linarith
  have hb := accuracy_log_bounds p hp hpHalf k
  have hr := abs_le.mp (root_log_error p hp hp1)
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hlo := mul_le_mul_of_nonneg_left hr.1 hk
  have hhi := mul_le_mul_of_nonneg_left hr.2 hk
  have hs : 0 ≤ p * (1 / 10 - p) := mul_nonneg hp (by linarith)
  have hsmall : 5 * p ^ 2 ≤ 3 * p := by nlinarith [hs]
  apply abs_le.mpr
  constructor
  · nlinarith [hb.1, sq_nonneg p, pow_nonneg hp 3]
  · nlinarith [hb.2, pow_nonneg hp 3]

end
end CompleteHistory
