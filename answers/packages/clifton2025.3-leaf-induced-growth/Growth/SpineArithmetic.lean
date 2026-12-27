module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Products of run lengths in the three-branch construction -/
@[expose] public section
namespace LeafGrowth.SpineArithmetic

/-- Largest product of parts at least two with sum `k + 2`. Three leaves of
additional cost contribute a part of three. -/
def maxProduct : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 4
  | k + 3 => 3 * maxProduct k

theorem part_le (k : ℕ) : k + 2 ≤ maxProduct k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k < 3
    · interval_cases k <;> decide
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    rw [maxProduct]
    have := ih j (by omega)
    omega

private theorem add_two (k : ℕ) : 2 * maxProduct k ≤ maxProduct (k + 2) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k < 3
    · interval_cases k <;> decide
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    rw [maxProduct, show j + 3 + 2 = (j + 2) + 3 by omega, maxProduct]
    have := ih j (by omega)
    omega

/-- Inserting a part of size `d` cannot improve on the optimum at the new cost. -/
theorem insert_part (d k : ℕ) (hd : 2 ≤ d) : d * maxProduct k ≤ maxProduct (k + d) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h : d < 5
    · interval_cases d
      · exact add_two k
      · rw [maxProduct]
      · calc
          4 * maxProduct k = 2 * (2 * maxProduct k) := by omega
          _ ≤ 2 * maxProduct (k + 2) := Nat.mul_le_mul_left _ (add_two k)
          _ ≤ _ := add_two (k + 2)
    obtain ⟨j, rfl⟩ : ∃ j, d = j + 3 := ⟨d - 3, by omega⟩
    calc
      (j + 3) * maxProduct k ≤ (3 * j) * maxProduct k := Nat.mul_le_mul_right _ (by omega)
      _ = 3 * (j * maxProduct k) := Nat.mul_assoc ..
      _ ≤ 3 * maxProduct (k + j) := Nat.mul_le_mul_left _ (ih j (by omega) (by omega))
      _ = maxProduct (k + (j + 3)) := by rw [← Nat.add_assoc, maxProduct]

theorem part_rate {p : ℝ} (hp : 3 / 2 ≤ p) {d : ℕ} (hd : 2 ≤ d) : (d : ℝ) ≤ p^d := by
  induction d, hd using Nat.le_induction with
  | base =>
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3/2) hp 2
    norm_num at h ⊢
    linarith
  | succ n hn ih =>
    have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Nat.cast_succ, pow_succ]
    calc
      (n : ℝ) + 1 ≤ n * (3/2) := by linarith
      _ ≤ p^n * p := mul_le_mul ih hp (by norm_num) (by positivity)

/-- The factor by which a completed gap multiplies the shifted first-letter count. -/
def multiplier (k : ℕ) : ℕ := 8 * maxProduct k - 7

theorem multiplier_cast (k : ℕ) : (multiplier k : ℝ) = 8 * (maxProduct k : ℝ) - 7 := by
  unfold multiplier
  rw [Nat.cast_sub (by have := part_le k; omega)]
  push_cast
  rfl

theorem multiplier_step (k : ℕ) : multiplier (k+3) = 3 * multiplier k + 14 := by
  unfold multiplier
  rw [maxProduct]
  have := part_le k
  omega

theorem rate_lower {p : ℝ} (hp : 0 < p) (hten : p^10 = 65) : 3/2 ≤ p := by
  apply (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 3/2) hp.le (by decide : 10 ≠ 0)).mp
  rw [hten]
  norm_num

private theorem rate_upper {p : ℝ} (hp : 0 < p) (hten : p^10 = 65) : p ≤ 19/12 := by
  apply (pow_le_pow_iff_left₀ hp.le (by norm_num : (0 : ℝ) ≤ 19/12) (by decide : 10 ≠ 0)).mp
  rw [hten]
  norm_num

/-- The six initial inequalities propagate in steps of three. At `k = 4`
the bound is attained, since the optimal two parts are both three. -/
theorem multiplier_rate {p : ℝ} (hp : 0 < p) (hten : p^10 = 65) (k : ℕ) :
    (multiplier k : ℝ) ≤ p^(k+6) := by
  have hlo := rate_lower hp hten
  have hhi := rate_upper hp hten
  have plow (n : ℕ) := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3/2) hlo n
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k < 6
    · interval_cases k
      · norm_num [multiplier, maxProduct] at ⊢
        linarith [plow 6]
      · norm_num [multiplier, maxProduct] at ⊢
        linarith [plow 7]
      · norm_num [multiplier, maxProduct] at ⊢
        linarith [plow 8]
      · norm_num [multiplier, maxProduct] at ⊢
        have hmul := mul_le_mul_of_nonneg_left hhi (pow_nonneg hp.le 9)
        rw [← pow_succ] at hmul
        norm_num at hmul
        linarith
      · norm_num [multiplier, maxProduct, hten]
      · norm_num [multiplier, maxProduct] at ⊢
        rw [show (11 : ℕ) = 10 + 1 by decide, pow_succ, hten]
        linarith
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have hj : 41 ≤ multiplier j := by
      by_cases hj : j < 4
      · have : j = 3 := by omega
        subst j
        decide
      · have := part_le j
        unfold multiplier
        omega
    have hj' : (41 : ℝ) ≤ multiplier j := by exact_mod_cast hj
    rw [multiplier_step, show j + 3 + 6 = j + 6 + 3 by omega, pow_add]
    push_cast
    calc
      3 * (multiplier j : ℝ) + 14 ≤ multiplier j * (3/2)^3 := by norm_num; linarith
      _ ≤ p^(j+6) * p^3 := mul_le_mul (ih j (by omega)) (plow 3) (by norm_num) (by positivity)

end LeafGrowth.SpineArithmetic
