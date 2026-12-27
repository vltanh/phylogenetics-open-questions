import UnstickingBootstrap.Model

open Filter MeasureTheory
open scoped BigOperators Topology

namespace UnstickingBootstrap

theorem sample_log_bound {J : Type*} [Fintype J] [Nonempty J]
    (n : ℕ) (nonemptySample : 0 < n)
    (fold : J → Fin n → ℝ) (theta mean : J → ℝ)
    (rootNonnegative : ∀ j, 0 ≤ theta j)
    (nonpositiveScore : ∀ j, theta j * mean j ≤ 0)
    (rootEquation : ∀ j, 0 < theta j →
       ∑ i, Real.exp (theta j * fold j i) = n)
    (maximumRadius : ∃ j i, 0 ≤ fold j i ∧ -fold j i ≤ mean j) :
    -Real.log n ≤ maxOn Finset.univ Finset.univ_nonempty (fun j => theta j * mean j) ∧
      maxOn Finset.univ Finset.univ_nonempty (fun j => theta j * mean j) ≤ 0 := by
  classical
  have one_le_n : (1 : ℝ) ≤ n := by exact_mod_cast nonemptySample
  have npos : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one one_le_n
  obtain ⟨j, i, foldNonnegative, meanFloor⟩ := maximumRadius
  unfold maxOn
  refine ⟨?_, Finset.sup'_le _ _ (fun j _ => nonpositiveScore j)⟩
  have belowMax := Finset.le_sup' (fun j => theta j * mean j) (Finset.mem_univ j)
  calc
    -Real.log n ≤ theta j * mean j := by
      rcases (rootNonnegative j).eq_or_lt with hzero | hpos
      · simp [← hzero, Real.log_nonneg one_le_n]
      · have expBound : Real.exp (theta j * fold j i) ≤ n := by
          rw [← rootEquation j hpos]
          exact Finset.single_le_sum (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i)
        have rootBound := (Real.le_log_iff_exp_le npos).mpr expBound
        have driftBound := mul_le_mul_of_nonneg_left meanFloor (rootNonnegative j)
        rw [mul_neg] at driftBound
        linarith
    _ ≤ _ := belowMax

theorem log_union_envelope (p best pageCount constant : ℝ)
    (pPositive : 0 < p) (bestPositive : 0 < best)
    (pagesPositive : 0 < pageCount)
    (lower : best * Real.exp (-constant) ≤ p)
    (upper : p ≤ pageCount * best) :
    -constant ≤ Real.log p - Real.log best ∧
      Real.log p - Real.log best ≤ Real.log pageCount := by
  have logLower := Real.log_le_log (mul_pos bestPositive (Real.exp_pos _)) lower
  have logUpper := Real.log_le_log pPositive upper
  rw [Real.log_mul bestPositive.ne' (Real.exp_ne_zero _), Real.log_exp] at logLower
  rw [Real.log_mul pagesPositive.ne' bestPositive.ne'] at logUpper
  constructor <;> linarith

theorem product_score_derivative (root mean : ℝ → ℝ) (t m d influence drift : ℝ)
    (rootAt : root 0 = t) (meanAt : mean 0 = m)
    (rootDeriv : HasDerivAt root (-influence / d) 0)
    (meanDeriv : HasDerivAt mean drift 0) :
    HasDerivAt (fun x => root x * mean x) (t * drift - (m / d) * influence) 0 := by
  have h := rootDeriv.mul meanDeriv
  rw [rootAt, meanAt] at h
  convert h using 1
  ring

theorem nonnegative_rescaling_of_maximum {J : Type*} (active : Finset J)
    (nonempty : active.Nonempty) (value : J → ℝ) (scale : ℝ)
    (nonnegative : 0 ≤ scale) :
    maxOn active nonempty (fun j => scale * value j) =
      scale * maxOn active nonempty value := by
  classical
  unfold maxOn
  obtain ⟨j, hj, attained⟩ := Finset.exists_mem_eq_sup' nonempty value
  apply le_antisymm
  · apply Finset.sup'_le
    intro k hk
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' value hk) nonnegative
  · rw [attained]
    exact Finset.le_sup' (fun k => scale * value k) hj

theorem joint_maximum_mean {Ω J : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (active : Finset J) (nonempty : active.Nonempty)
    (fitted fixed : Ω → J → ℝ)
    (fitIntegrable : Integrable (fun x => maxOn active nonempty (fitted x)) μ)
    (fixedIntegrable : Integrable (fun x => maxOn active nonempty (fixed x)) μ) :
    (∫ x, pairedError active nonempty (fitted x) (fixed x) ∂μ) =
      (∫ x, maxOn active nonempty (fitted x) ∂μ) -
        (∫ x, maxOn active nonempty (fixed x) ∂μ) := by
  exact integral_sub fitIntegrable fixedIntegrable

theorem ordinary_bootstrap_coefficient (bFit bFixed resampleMean : ℝ)
    (gaussianSum : resampleMean = Real.sqrt 2 * bFit) :
    2 * bFit - resampleMean - bFixed =
      (2 - Real.sqrt 2) * bFit - bFixed := by
  rw [gaussianSum]
  ring

theorem paired_correction_cancels_leading_mean
    (original correction : ℕ → ℝ) (bFit bFixed : ℝ)
    (originalLimit : Tendsto original atTop (𝓝 (bFit - bFixed)))
    (correctionLimit : Tendsto correction atTop (𝓝 (bFit - bFixed))) :
    Tendsto (fun n => original n - correction n) atTop (𝓝 0) := by
  have h := originalLimit.sub correctionLimit
  simpa using h

theorem exponential_three_page_contrasts :
    (2 : ℚ) * (2/3)^2 = 8/9 ∧
    (2 : ℚ) * (2/3)^2 + 2*(2/3)*(16/9)*(27/32) + (16/9)^2*(2/5) = 1682/405 ∧
    ((1682/405 : ℚ) / (8/9)) = 841/180 := by
  norm_num

theorem exponential_correction_strict_improvement :
    0 < (2 - Real.sqrt 2) * (29 / (6 * Real.sqrt 5)) - 1 ∧
    (2 - Real.sqrt 2) * (29 / (6 * Real.sqrt 5)) - 1 <
      29 / (6 * Real.sqrt 5) - 1 := by
  have hTwoUpper : Real.sqrt 2 < 3/2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hTwoLower : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hFiveUpper : Real.sqrt 5 < 9/4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h5 : 0 < 6 * Real.sqrt 5 := by positivity
  have hRatio : 0 < 29 / (6 * Real.sqrt 5) := by positivity
  constructor
  · have hNumerator : 6 * Real.sqrt 5 < (2 - Real.sqrt 2) * 29 := by linarith
    have h := (lt_div_iff₀ h5).2 (show (1 : ℝ) * (6 * Real.sqrt 5) <
      (2 - Real.sqrt 2) * 29 by simpa using hNumerator)
    rw [mul_div_assoc] at h
    linarith
  · have h := mul_lt_mul_of_pos_right (show 2 - Real.sqrt 2 < 1 by linarith) hRatio
    linarith


theorem maximum_stability {J : Type*} (pages : Finset J) (nonempty : pages.Nonempty)
    (fit population : J → ℝ) (radius : ℝ)
    (close : ∀ j ∈ pages, |fit j - population j| ≤ radius) :
    |maxOn pages nonempty fit - maxOn pages nonempty population| ≤ radius := by
  classical
  have fitUpper : maxOn pages nonempty fit ≤ maxOn pages nonempty population + radius := by
    apply Finset.sup'_le
    intro j hj
    have hfit := (abs_le.mp (close j hj)).2
    have hpop := Finset.le_sup' population hj
    change population j ≤ maxOn pages nonempty population at hpop
    linarith
  have popUpper : maxOn pages nonempty population ≤ maxOn pages nonempty fit + radius := by
    apply Finset.sup'_le
    intro j hj
    have hpop := (abs_le.mp (close j hj)).1
    have hfit := Finset.le_sup' fit hj
    change fit j ≤ maxOn pages nonempty fit at hfit
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem near_tie_recovers_active {J : Type*} (pages : Finset J) (nonempty : pages.Nonempty)
    (fit population : J → ℝ) (radius threshold : ℝ)
    (close : ∀ j ∈ pages, |fit j - population j| ≤ radius)
    (thresholdLarge : 2 * radius ≤ threshold)
    (inactiveGap : ∀ j ∈ pages, population j < maxOn pages nonempty population →
      threshold + 2 * radius < maxOn pages nonempty population - population j)
    (j : J) (hj : j ∈ pages) :
    population j = maxOn pages nonempty population ↔
      maxOn pages nonempty fit - fit j ≤ threshold := by
  have ⟨maxLower, maxUpper⟩ := abs_le.mp (maximum_stability pages nonempty fit population radius close)
  have ⟨fitLower, fitUpper⟩ := abs_le.mp (close j hj)
  constructor
  · intro winners
    linarith
  · intro included
    have hpop : population j ≤ maxOn pages nonempty population := Finset.le_sup' population hj
    by_contra! different
    have tooFar := inactiveGap j hj (lt_of_le_of_ne hpop different)
    linarith

theorem clipping_preserves_log_bound (fitted average target : ℝ) (targetNonpositive : target ≤ 0) :
    |clippedLogCorrection fitted average - target| ≤ |2 * fitted - average - target| := by
  unfold clippedLogCorrection
  by_cases h : 2 * fitted - average ≤ 0
  · simp [min_eq_right h]
  · have hpositive : 0 ≤ 2 * fitted - average := (lt_of_not_ge h).le
    have hdiff : 0 ≤ 2 * fitted - average - target := by linarith
    rw [min_eq_left hpositive, abs_of_nonneg hdiff, abs_of_nonneg (by linarith : 0 ≤ 0 - target)]
    linarith

end UnstickingBootstrap
