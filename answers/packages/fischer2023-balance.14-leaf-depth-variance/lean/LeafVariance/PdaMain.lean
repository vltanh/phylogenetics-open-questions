import LeafVariance.PdaRecurrences
import LeafVariance.PdaSupport

namespace LeafVariance

theorem pdaSum_congr (n : ℕ) (f g : Tree → ℚ)
    (h : ∀ t ∈ planeTrees n, f t = g t) : pdaSum n f = pdaSum n g := by
  exact congrArg List.sum (List.map_congr_left h)

theorem rawMoment_count (n : ℕ) :
    rawMoment 0 n = ((planeTrees n).length : ℚ) := by
  have hConstant : treeMonomial 0 = (fun _ => (1 : ℚ)) := by
    funext t
    norm_num [treeMonomial, degrees]
  rw [rawMoment, pdaSum, hConstant, sum_map_constant, mul_one]

/-- Normalizing constant of the finite uniform experiment. -/
theorem planeTrees_count (n : ℕ) (hn : 1 ≤ n) :
    ((planeTrees n).length : ℚ) = catalanWeight n := by
  rw [← rawMoment_count, rawMoment_candidate]
  norm_num [candidate, series00, pda_kernel_zero n hn, catalanWeight] <;> ring

/-- Pointwise conversion to the two root-moment statistics. -/
theorem pda_leafVariance (n : ℕ) (hn : 1 ≤ n) (t : Tree) (ht : t ∈ planeTrees n) :
    leafVariance t.depths =
      (1 / (n : ℚ)) * treeMonomial 2 t +
      (-(1 / (n : ℚ) ^ 2)) * treeMonomial 3 t := by
  have hlen : t.depths.length = n := by
    rw [Tree.depths_length, planeTrees_leaves n t ht]
  have hq : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp only [leafVariance, hlen]
  norm_num [treeMonomial, degrees, treeS, treeQ] <;>
    field_simp [hq] <;> ring

theorem pda_leafVariance_square (n : ℕ) (hn : 1 ≤ n) (t : Tree)
    (ht : t ∈ planeTrees n) :
    leafVariance t.depths ^ 2 =
      (1 / (n : ℚ) ^ 2) * treeMonomial 6 t +
      (-(2 / (n : ℚ) ^ 3)) * treeMonomial 7 t +
      (1 / (n : ℚ) ^ 4) * treeMonomial 8 t := by
  have hq : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [pda_leafVariance n hn t ht]
  norm_num [treeMonomial, degrees] <;> field_simp [hq] <;> ring

/-- The actual finite mean equals the explicit coefficient formula. -/
theorem pda_actual_mean_coefficients (n : ℕ) (hn : 1 ≤ n) :
    pdaActualMean n = pdaMean n := by
  have hq : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hc : catalanWeight n ≠ 0 := ne_of_gt (pda_catalan_pos n hn)
  have hs := pdaSum_congr n (fun t => leafVariance t.depths)
    (fun t => (1 / (n : ℚ)) * treeMonomial 2 t +
      (-(1 / (n : ℚ) ^ 2)) * treeMonomial 3 t)
    (fun t ht => pda_leafVariance n hn t ht)
  unfold pdaActualMean
  rw [hs, pdaSum_add, pdaSum_scale, pdaSum_scale, planeTrees_count n hn]
  change ((1 / (n : ℚ)) * rawMoment 2 n +
      (-(1 / (n : ℚ) ^ 2)) * rawMoment 3 n) / catalanWeight n = pdaMean n
  rw [rawMoment_candidate, rawMoment_candidate]
  norm_num [candidate, pdaMean, pdaMeanNumerator] <;> field_simp [hq, hc] <;> ring

theorem pda_actual_second_coefficients (n : ℕ) (hn : 1 ≤ n) :
    pdaSum n (fun t => leafVariance t.depths ^ 2) / (planeTrees n).length =
      pdaSecond n := by
  have hq : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hc : catalanWeight n ≠ 0 := ne_of_gt (pda_catalan_pos n hn)
  have hs := pdaSum_congr n (fun t => leafVariance t.depths ^ 2)
    (fun t => (1 / (n : ℚ) ^ 2) * treeMonomial 6 t +
      (-(2 / (n : ℚ) ^ 3)) * treeMonomial 7 t +
      (1 / (n : ℚ) ^ 4) * treeMonomial 8 t)
    (fun t ht => pda_leafVariance_square n hn t ht)
  rw [hs, pdaSum_add, pdaSum_add, pdaSum_scale, pdaSum_scale, pdaSum_scale,
    planeTrees_count n hn]
  change ((1 / (n : ℚ) ^ 2) * rawMoment 6 n +
      (-(2 / (n : ℚ) ^ 3)) * rawMoment 7 n +
      (1 / (n : ℚ) ^ 4) * rawMoment 8 n) / catalanWeight n = pdaSecond n
  rw [rawMoment_candidate, rawMoment_candidate, rawMoment_candidate]
  norm_num [candidate, pdaSecond, pdaSecondNumerator] <;> field_simp [hq, hc] <;> ring

/-- The known PDA mean, recovered from the actual uniform tree experiment. -/
theorem pda_actual_mean_closed (n : ℕ) (hn : 1 ≤ n) :
    pdaActualMean n = pdaMeanClosed n := by
  rw [pda_actual_mean_coefficients n hn, pda_mean_closed n hn]

/-- Closed variance of the leaf-depth variance for every positive PDA leaf count. -/
theorem pda_actual_variance_closed (n : ℕ) (hn : 1 ≤ n) :
    pdaActualVariance n = pdaVarianceClosed n := by
  unfold pdaActualVariance
  rw [pda_actual_second_coefficients n hn, pda_actual_mean_coefficients n hn]
  exact pda_variance_closed n hn

end LeafVariance
