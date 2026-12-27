import MTP2Information.Information

noncomputable section
open scoped BigOperators
namespace MTP2Information

theorem law_structure (n : ℕ) :
    (∑ w : Word (n + 1), mass (n + 1) w) = 1 ∧
    (∀ w : Word (n + 1), 0 < mass (n + 1) w) ∧
    MTP2 (n + 1) (mass (n + 1)) ∧
    (∀ (e : Equiv.Perm (Fin (n + 1))) (w : Word (n + 1)),
      mass (n + 1) (w ∘ e) = mass (n + 1) w) ∧
    (∀ w : Word (n + 1), mass (n + 1) (flip w) = mass (n + 1) w) := by
  exact ⟨mass_sum _, mass_pos _, mass_mtp2 n, mass_exchangeable _, mass_flip _⟩

theorem information_profiles (m : ℕ) :
    jointInfo (m + 1) = informationConstant / denom (m + 1) ∧
    singleInfo m = binaryInfo (1 / denom (m + 1)) ∧
    allSinglesInfo m = (m + 1 : ℝ) * singleInfo m ∧
    0 < singleInfo m := by
  exact ⟨jointInfo_formula (by omega), singleInfo_formula m,
    allSinglesInfo_formula m, singleInfo_pos m⟩

/-- An exact integer certificate; floating-point logarithms play no role. -/
lemma integer_certificate : (2 : ℕ) ^ 46 * 5 ^ 15 < 3 ^ 51 := by
  norm_num

lemma logarithmic_certificate :
    0 < 51 * Real.log 3 - 46 * Real.log 2 - 15 * Real.log 5 := by
  have hn : (2 : ℝ) ^ 46 * 5 ^ 15 < 3 ^ 51 := by
    exact_mod_cast integer_certificate
  have hlog := Real.log_lt_log (show 0 < (2 : ℝ) ^ 46 * 5 ^ 15 by positivity) hn
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog
  linarith

lemma four_bit_gap :
    jointInfo 3 - 3 * singleInfo 2 =
      (51 * Real.log 3 - 46 * Real.log 2 - 15 * Real.log 5) / 9 := by
  have hC : informationConstant = 5 * Real.log 2 - 3 * Real.log 3 := by
    have h : (32 / 27 : ℝ) = 2 ^ 5 / 3 ^ 3 := by norm_num
    rw [informationConstant, h, Real.log_div (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    norm_num
  have h10 : Real.log (10 / 9 : ℝ) = Real.log 2 + Real.log 5 - 2 * Real.log 3 := by
    have h : (10 / 9 : ℝ) = 2 * 5 / 3 ^ 2 := by norm_num
    rw [h, Real.log_div (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have h8 : Real.log (8 / 9 : ℝ) = 3 * Real.log 2 - 2 * Real.log 3 := by
    have h : (8 / 9 : ℝ) = 2 ^ 3 / 3 ^ 2 := by norm_num
    rw [h, Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
  rw [jointInfo_formula (by decide : 0 < 3), singleInfo_formula, hC]
  norm_num [denom, binaryInfo]
  rw [h10, h8]
  ring

/-- A normalized, positive MTP2 four-bit distribution violating the proposed inequality. -/
theorem four_bit_obstruction :
    MTP2 4 (mass 4) ∧
    (∑ w : Word 4, mass 4 w) = 1 ∧
    (∀ w : Word 4, 0 < mass 4 w) ∧
    allSinglesInfo 2 < jointInfo 3 := by
  refine ⟨mass_mtp2 3, mass_sum 4, mass_pos 4, ?_⟩
  rw [allSinglesInfo_formula]
  norm_num
  have h := div_pos logarithmic_certificate (show (0 : ℝ) < 9 by norm_num)
  rw [← four_bit_gap] at h
  linarith

/-- Quantitative failure for every dimension: the factor is exponential in the
number `m+1` of observations. Both information quantities are actual finite sums. -/
theorem exponential_amplification (m : ℕ) :
    amplification m * allSinglesInfo m ≤ jointInfo (m + 1) := by
  rw [allSinglesInfo_formula]
  have hd : 0 < denom (m + 1) := denom_pos _
  have hm : (0 : ℝ) < m + 1 := by positivity
  have hp := mul_le_mul_of_nonneg_left (singleInfo_upper m)
    (show 0 ≤ (5 / 32 : ℝ) * denom (m + 1) by positivity)
  have hc := div_le_div_of_nonneg_right informationConstant_lower hd.le
  have he : amplification m * ((m + 1 : ℝ) * singleInfo m) =
      ((5 / 32 : ℝ) * denom (m + 1)) * singleInfo m := by
    unfold amplification
    field_simp [ne_of_gt hm]
    <;> ring
  have he' : ((5 / 32 : ℝ) * denom (m + 1)) * (1 / denom (m + 1) ^ 2) =
      (5 / 32 : ℝ) / denom (m + 1) := by
    field_simp [ne_of_gt hd]
    <;> ring
  rw [he, jointInfo_formula (by omega : 0 < m + 1)]
  rw [he'] at hp
  exact hp.trans hc

private lemma square_le_two_pow (n : ℕ) (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    calc
      (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1) := by rw [pow_succ]; omega

/-- There is no dimension-independent multiplicative repair of Shannon
subadditivity on this class of MTP2 laws. -/
theorem no_uniform_constant (K : ℕ) :
    ∃ m : ℕ, (K : ℝ) * allSinglesInfo m < jointInfo (m + 1) := by
  let m : ℕ := 32 * (K + 1)
  have hm : 4 ≤ m + 1 := by omega
  have hpow : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ (m + 1) := by
    exact_mod_cast square_le_two_pow (m + 1) hm
  have hr : (0 : ℝ) < m + 1 := by positivity
  have hrel : (m + 1 : ℝ) = 32 * ((K : ℝ) + 1) + 1 := by
    dsimp [m]
    push_cast
    ring
  have hK : (K : ℝ) < amplification m := by
    unfold amplification
    rw [lt_div_iff₀ hr]
    unfold denom
    have hK0 : (0 : ℝ) ≤ K := by positivity
    norm_num at hpow
    nlinarith
  have hpositive : 0 < allSinglesInfo m := by
    rw [allSinglesInfo_formula]
    exact mul_pos hr (singleInfo_pos m)
  refine ⟨m, ?_⟩
  exact (mul_lt_mul_of_pos_right hK hpositive).trans_le (exponential_amplification m)

end MTP2Information
