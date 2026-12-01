import LeafVariance.YuleJets

namespace LeafVariance

theorem harmonic_succ (n : ℕ) :
    harmonic (n + 1) = harmonic n + 1 / ((n : ℚ) + 1) := by
  simp [harmonic, Finset.sum_range_succ]

theorem harmonic2_succ (n : ℕ) :
    harmonic2 (n + 1) = harmonic2 n + 1 / (((n : ℚ) + 1) ^ 2) := by
  simp [harmonic2, Finset.sum_range_succ]

theorem jetH_succ (r k : ℕ) :
    jetH r (k + 1) = jetH r k + 1 / ((k : ℚ) + 1 + r) := by
  simp [jetH, Finset.sum_range_succ]

theorem jetH2_succ (r k : ℕ) :
    jetH2 r (k + 1) = jetH2 r k + 1 / (((k : ℚ) + 1 + r) ^ 2) := by
  simp [jetH2, Finset.sum_range_succ]

theorem jetH_harmonic (r k : ℕ) :
    jetH r k = harmonic (k + r) - harmonic r := by
  induction k with
  | zero => simp [jetH]
  | succ k ih =>
      rw [jetH_succ, ih, show k + 1 + r = (k + r) + 1 by omega, harmonic_succ]
      push_cast
      ring

theorem jetH2_harmonic (r k : ℕ) :
    jetH2 r k = harmonic2 (k + r) - harmonic2 r := by
  induction k with
  | zero => simp [jetH2]
  | succ k ih =>
      rw [jetH2_succ, ih, show k + 1 + r = (k + r) + 1 by omega, harmonic2_succ]
      push_cast
      ring

/-- Rising binomial factors for the four eigenvalues. -/
def risingFactor (r k : ℕ) : ℚ :=
  let n := (k : ℚ) + 1
  match r with
  | 1 => n
  | 2 => n * (n + 1) / 2
  | 3 => n * (n + 1) * (n + 2) / 6
  | 4 => n * (n + 1) * (n + 2) * (n + 3) / 24
  | _ => 0

theorem jet0_small (r k : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 4) :
    jet0 r k = risingFactor r k := by
  induction k with
  | zero => interval_cases r <;> norm_num [risingFactor]
  | succ k ih =>
      have hk : (k : ℚ) + 1 ≠ 0 := by positivity
      apply mul_left_cancel₀ hk
      rw [jet0_step, ih]
      interval_cases r <;> norm_num [risingFactor] <;> push_cast <;> ring

theorem yule_W_closed (k : ℕ) :
    yuleMoment k varianceNumerator = ((k : ℚ) + 1) ^ 2 * yuleMean (k + 1) := by
  have h1 : (k : ℚ) + 1 ≠ 0 := by positivity
  have h2 : (k : ℚ) + 2 ≠ 0 := by positivity
  rw [yule_W]
  unfold jet1 yuleMean
  rw [jet0_small 1 k (by omega) (by omega),
    jet0_small 2 k (by omega) (by omega), jetH_harmonic]
  simp only [harmonic_succ (k+1)]
  norm_num [risingFactor, harmonic, Finset.sum_range_succ] <;>
    push_cast <;> field_simp [h1, h2] <;> ring

theorem yule_W2_closed (k : ℕ) :
    yuleMoment k (fun x => varianceNumerator x ^ 2) =
      ((k : ℚ) + 1) ^ 4 * (yuleVariance (k + 1) + yuleMean (k + 1) ^ 2) := by
  have h1 : (k : ℚ) + 1 ≠ 0 := by positivity
  have h2 : (k : ℚ) + 2 ≠ 0 := by positivity
  have h3 : (k : ℚ) + 3 ≠ 0 := by positivity
  have h4 : (k : ℚ) + 4 ≠ 0 := by positivity
  rw [yule_W2]
  unfold yuleW2Jets jet1 jet2 yuleVariance yuleMean
  simp only [jet0_small 1 k (by omega) (by omega),
    jet0_small 2 k (by omega) (by omega),
    jet0_small 3 k (by omega) (by omega),
    jet0_small 4 k (by omega) (by omega), jetH_harmonic, jetH2_harmonic]
  simp only [harmonic_succ (k+3), harmonic_succ (k+2), harmonic_succ (k+1),
    harmonic2_succ (k+3), harmonic2_succ (k+2), harmonic2_succ (k+1)]
  norm_num [risingFactor, harmonic, harmonic2, Finset.sum_range_succ] <;>
    push_cast <;> field_simp [h1, h2, h3, h4] <;> ring

theorem leafVariance_numerator (xs : List ℚ) (h : xs.length ≠ 0) :
    leafVariance xs = varianceNumerator (statistics xs) / (xs.length : ℚ) ^ 2 := by
  have hq : (xs.length : ℚ) ≠ 0 := by exact_mod_cast h
  simp only [leafVariance, varianceNumerator, statistics_zero, statistics_one]
  norm_num [statistics]
  field_simp [hq] <;> ring

theorem yule_expectation_statistic (k : ℕ) (a : ℚ) (f : List ℚ → ℚ) (g : Stats → ℚ)
    (h : ∀ xs ∈ depthHistories k, f xs = a * g (statistics xs)) :
    yuleExpectation k f = a * yuleMoment k g := by
  have hm : (depthHistories k).map f =
      (depthHistories k).map (fun xs => a * g (statistics xs)) := by
    exact List.map_congr_left h
  simp only [yuleMoment, yuleExpectation]
  rw [hm, sum_map_smul]
  ring

/-- The known mean is recovered from the same literal Yule experiment. -/
theorem yule_mean_closed (k : ℕ) : yuleActualMean k = yuleMean (k + 1) := by
  have h1 : (k : ℚ) + 1 ≠ 0 := by positivity
  have hm : yuleActualMean k =
      (1 / (((k : ℚ) + 1) ^ 2)) * yuleMoment k varianceNumerator := by
    apply yule_expectation_statistic
    intro xs hxs
    have hs := history_leaf_count k xs hxs
    rw [leafVariance_numerator xs (by omega), hs]
    push_cast
    ring
  rw [hm, yule_W_closed]
  field_simp [h1]

/-- Closed variance of the leaf-depth variance for every Yule leaf count. -/
theorem yule_variance_closed (k : ℕ) :
    yuleActualVariance k = yuleVariance (k + 1) := by
  have h1 : (k : ℚ) + 1 ≠ 0 := by positivity
  have hs : yuleExpectation k (fun xs => leafVariance xs ^ 2) =
      (1 / (((k : ℚ) + 1) ^ 4)) *
        yuleMoment k (fun x => varianceNumerator x ^ 2) := by
    apply yule_expectation_statistic
    intro xs hxs
    have hc := history_leaf_count k xs hxs
    rw [leafVariance_numerator xs (by omega), hc]
    push_cast
    field_simp [h1] <;> ring
  unfold yuleActualVariance
  rw [hs, yule_W2_closed, yule_mean_closed]
  field_simp [h1] <;> ring

end LeafVariance
