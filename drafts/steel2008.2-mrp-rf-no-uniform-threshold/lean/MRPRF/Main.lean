import MRPRF.Moments
import MRPRF.Convolution

namespace MRPRF

noncomputable section
open scoped BigOperators

theorem central_ratio_pos (m : ℕ) : 0 < centralRatio m := by
  unfold centralRatio
  exact div_pos (mul_pos (by positivity) (by positivity)) (oddFact_pos _)

/-- A rational Wallis-type recurrence, proved directly from double factorials. -/
theorem central_ratio_succ (m : ℕ) :
    (2 * (m : ℝ) + 1) * centralRatio (m + 1) =
      2 * ((m : ℝ) + 1) * centralRatio m := by
  unfold centralRatio
  rw [pow_succ, Nat.factorial_succ, oddFact]
  push_cast
  have ha : oddFact m ≠ 0 := ne_of_gt (oddFact_pos _)
  have hb : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- Elementary lower bound; no asymptotic approximation is used. -/
theorem central_ratio_square (m : ℕ) :
    3 * (m : ℝ) + 1 ≤ centralRatio m ^ 2 := by
  induction m with
  | zero => norm_num [centralRatio, oddFact]
  | succ m ih =>
      have hrec := central_ratio_succ m
      have hs := congrArg (fun z : ℝ => z ^ 2) hrec
      have hm := mul_le_mul_of_nonneg_left ih
        (by positivity : 0 ≤ 4 * ((m : ℝ) + 1) ^ 2)
      have hd : 0 < (2 * (m : ℝ) + 1) ^ 2 := by positivity
      apply (mul_le_mul_iff_of_pos_right hd).mp
      push_cast
      nlinarith

/-- The lower bound applies to the direct finite Fitch-character moment. -/
theorem uniform_gap_lower (r : ℕ) :
    centralRatio (4 * r + 4) / 64 ≤ uniformGap r := by
  rw [uniform_gap_moment]
  have h := mul_le_mul_of_nonneg_left (pair_moment_lower r r)
    (div_nonneg (central_ratio_pos (4 * r + 4)).le (by norm_num : (0 : ℝ) ≤ 2))
  nlinarith

/-- The entire Gibbs perturbation costs at most a constant independent of n. -/
theorem perturbation_bound (r : ℕ) (q : ℝ) (hq : 1 ≤ q) :
    (4 * (r : ℝ) + 3) * (rfMoment (4 * r + 4) q - 1) ≤
      (3 / 2 : ℝ) * (q - 1) * Real.exp (3 * (q - 1)) := by
  have h := rfMoment_sub_one_le (4 * r + 4) (by omega) q hq
  have hmul := mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ 4 * (r : ℝ) + 3)
  have hv : 0 ≤ q - 1 := sub_nonneg.mpr hq
  have hb : 0 ≤ 3 * (q - 1) * Real.exp (3 * (q - 1)) := by positivity
  have hd : 0 < 2 * (((4 * r + 4 : ℕ) : ℝ)) - 1 := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) r]
  have hfrac : (4 * (r : ℝ) + 3) *
      (3 * (q - 1) * Real.exp (3 * (q - 1)) /
        (2 * (((4 * r + 4 : ℕ) : ℝ)) - 1)) ≤
      (3 / 2 : ℝ) * (q - 1) * Real.exp (3 * (q - 1)) := by
    rw [show (3 / 2 : ℝ) * (q - 1) * Real.exp (3 * (q - 1)) =
      (3 * (q - 1) * Real.exp (3 * (q - 1))) / 2 by ring,
      ← mul_div_assoc]
    apply (div_le_iff₀ hd).2
    push_cast
    nlinarith
  exact hmul.trans hfrac

/-- Quantitative sufficient condition at a specified taxon count n=4r+6.
This is a proved expression in the actual Fitch and refinement-count data. -/
theorem finite_size_positive (r : ℕ) (q : ℝ) (hq : 1 ≤ q)
    (hsize : (96 * (q - 1) * Real.exp (3 * (q - 1))) ^ 2 < 12 * (r : ℝ) + 13) :
    0 < certificateMargin r q := by
  have hc := central_ratio_square (4 * r + 4)
  have hp := central_ratio_pos (4 * r + 4)
  have hu := uniform_gap_lower r
  have he := perturbation_bound r q hq
  have hv : 0 ≤ q - 1 := sub_nonneg.mpr hq
  have hk : 0 ≤ 96 * (q - 1) * Real.exp (3 * (q - 1)) := by positivity
  have hg : 96 * (q - 1) * Real.exp (3 * (q - 1)) < centralRatio (4 * r + 4) := by
    push_cast at hc
    nlinarith
  unfold certificateMargin
  nlinarith

/-- Every fixed RF tilt has positive certificates at arbitrarily large orders. -/
theorem arbitrarily_large_positive (q : ℝ) (hq : 1 ≤ q) (N : ℕ) :
    ∃ r : ℕ, N ≤ r ∧ 0 < certificateMargin r q := by
  obtain ⟨t, ht⟩ := exists_nat_gt ((96 * (q - 1) * Real.exp (3 * (q - 1))) ^ 2)
  refine ⟨t + N, by omega, finite_size_positive (t + N) q hq ?_⟩
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) t, Nat.cast_nonneg (α := ℝ) N]

/-- Standard symmetric-difference RF convention, with no rescaling loophole. -/
theorem every_fixed_beta (β : ℝ) (hβ : 0 ≤ β) (N : ℕ) :
    ∃ r : ℕ, N ≤ r ∧ 0 < certificateMargin r (Real.exp (2 * β)) := by
  have hq : 1 ≤ Real.exp (2 * β) := by
    simpa using Real.exp_le_exp.mpr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hβ)
  exact arbitrarily_large_positive _ hq N

end

end MRPRF
