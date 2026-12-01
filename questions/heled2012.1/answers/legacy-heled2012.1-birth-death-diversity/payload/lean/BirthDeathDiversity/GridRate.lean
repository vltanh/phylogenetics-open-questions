module

public import BirthDeathDiversity.BetaGrid

@[expose] public section

noncomputable section

set_option maxRecDepth 2000

namespace BirthDeathDiversity

open MeasureTheory Set ProbabilityTheory
open scoped BigOperators

theorem integerBetaNormalizer_reciprocal (p q : ℕ) :
    1 / integerBetaNormalizer p q =
      ((p + q + 1 : ℕ) : ℝ) * ((p + q).choose p : ℝ) := by
  have hp : (p.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero p
  have hq : (q.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero q
  have hc : ((p + q).choose p : ℝ) * (p.factorial : ℝ) * (q.factorial : ℝ) =
      ((p + q).factorial : ℝ) := by
    exact_mod_cast (by
      simpa [Nat.add_comm, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
        Nat.add_choose_mul_factorial_mul_factorial q p)
  unfold integerBetaNormalizer
  rw [one_div, inv_div]
  apply (div_eq_iff (mul_ne_zero hp hq)).mpr
  rw [Nat.factorial_succ, Nat.cast_mul, ← hc]
  push_cast
  ring

theorem integer_beta_polynomial_le (p q : ℕ) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 / integerBetaNormalizer p q) * x ^ p * (1 - x) ^ q ≤ (p + q + 1 : ℕ) := by
  have hterm : x ^ p * (1 - x) ^ q * ((p + q).choose p : ℝ) ≤ 1 := by
    have hsum := Finset.single_le_sum
      (s := Finset.range (p + q + 1))
      (f := fun j => x ^ j * (1 - x) ^ (p + q - j) * ((p + q).choose j : ℝ))
      (fun j _ => by positivity)
      (show p ∈ Finset.range (p + q + 1) by simp)
    have hsub : p + q - p = q := by omega
    rw [hsub, ← add_pow] at hsum
    simpa using hsum
  rw [integerBetaNormalizer_reciprocal]
  have h := mul_le_mul_of_nonneg_left hterm
    (Nat.cast_nonneg (p + q + 1) : (0 : ℝ) ≤ (p + q + 1 : ℕ))
  nlinarith

theorem rank_beta_cell_le {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (rankAgeMeasure n k).real (Ioc a b) ≤ (n : ℝ) * (b - a) := by
  have hpq : n - k + (k - 1) + 1 = n := by omega
  have heq : (rankAgeMeasure n k).real (Ioc a b) =
      ∫ x in a..b, (1 / integerBetaNormalizer (n - k) (k - 1)) *
        (x ^ (n - k) * (1 - x) ^ (k - 1)) := by
    rw [rank_beta_cell_formula hk ha hab hb, intervalIntegral.integral_const_mul,
      beta_polynomial_integral]
    unfold betaCellMassFormula
    ring
  rw [heq]
  calc
    _ ≤ ∫ _x in a..b, (n : ℝ) := by
      apply intervalIntegral.integral_mono_on hab
        ((by fun_prop : Continuous (fun x : ℝ =>
          (1 / integerBetaNormalizer (n - k) (k - 1)) *
          (x ^ (n - k) * (1 - x) ^ (k - 1)))).intervalIntegrable a b)
        (continuous_const.intervalIntegrable a b)
      intro x hx
      have h := integer_beta_polynomial_le (n - k) (k - 1)
        (ha.trans hx.1) (hx.2.trans hb)
      simpa only [hpq, mul_assoc] using h
    _ = _ := by simp; ring

theorem uniform_rank_bin_le {n k m i : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (hm : 0 < m) (hi : i < m) :
    binMass (rankAgeMeasure n k) (uniformCut m) i ≤ (n : ℝ) / m := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have ha : 0 ≤ uniformCut m i := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hab := uniformCut_monotone m (Nat.le_succ i)
  have hb : uniformCut m (i + 1) ≤ 1 := by
    have h := uniformCut_monotone m (by omega : i + 1 ≤ m)
    simpa [uniformCut, hm0] using h
  have h := rank_beta_cell_le (n := n) hk hkn ha hab hb
  change binMass (rankAgeMeasure n k) (uniformCut m) i ≤ _ at h
  convert h using 1 <;> unfold uniformCut <;> push_cast <;> ring

theorem rank_maxBinMass_le {n k m : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (hm : 0 < m) :
    maxBinMass (rankAgeMeasure n k) (uniformCut m) m ≤ (n : ℝ) / m := by
  have h : (Finset.range m).sup' ⟨0, Finset.mem_range.mpr hm⟩
      (binMass (rankAgeMeasure n k) (uniformCut m)) ≤ (n : ℝ) / m := by
    apply Finset.sup'_le
    intro i hi
    exact uniform_rank_bin_le hk hkn hm (Finset.mem_range.mp hi)
  simpa only [maxBinMass, dif_pos hm] using h

theorem laplaceGridBound_le {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m) :
    laplaceGridBound n m ≤ (n : ℝ) / m := by
  calc
    _ ≤ ∑ k ∈ Finset.Icc 2 n, pairRankWeight n k * ((n : ℝ) / m) := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_left
        (rank_maxBinMass_le (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 hm)
        (pairRankWeight_nonneg hn (Finset.mem_Icc.mp hk).1)
    _ = _ := by rw [← Finset.sum_mul, pairRankWeight_sum hn, one_mul]

theorem asd_grid_width_rate {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
    {birth death N s : ℝ} (hb : 0 < birth) (hd : death ≤ birth)
    (hN : 0 < N) (hs : 0 ≤ s) :
    asdUpper n m birth death N s - asdLower n m birth death N s ≤
      (3 * (n : ℝ)) / (4 * (m : ℝ) * (1 + s * N)) := by
  have hden : 0 < 1 + s * N := by positivity
  refine (asd_grid_enclosure hn hm hb hd hN hs).2.2.trans ?_
  have h := mul_le_mul_of_nonneg_left (laplaceGridBound_le hn hm)
    (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have h' := (div_le_div_iff_of_pos_right hden).mpr h
  convert h' using 1
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end BirthDeathDiversity
