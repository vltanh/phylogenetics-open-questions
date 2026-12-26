import BootstrapChain.Defs

noncomputable section
open scoped BigOperators Classical
open Filter Topology

namespace BootstrapChainChallenge

theorem changed_scores {n m k : ℕ} (table : Fin k → Fin n → ℝ)
    (offset : Fin k → ℝ) (w v : Resample n m) (j : Fin k) (R : Finset (Fin m))
    (h : ∀ i : Fin m, i ∉ R → w i = v i) :
    score table offset v j =
      score table offset w j + R.sum (fun i => table j (v i) - table j (w i)) := by
  sorry

theorem refresh_probability {n m r : ℕ} (hn : 0 < n) (hr : 1 ≤ r) (hm : r ≤ m)
    (w : Resample n m) :
    (∀ v : Resample n m, 0 ≤ refresh r w v ∧ refresh r w v = refresh r v w) ∧
      (∑ v : Resample n m, refresh r w v) = 1 := by
  sorry

theorem exact_joint_target {n m k r : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hr : 1 ≤ r) (hm : r ≤ m) (scores : Resample n m → Fin k → ℝ)
    (weights : Fin k → ℝ) (hw : ∀ j, 0 < weights j) (beta : Option ℝ) :
    let law := conditional scores weights beta
    (∀ x y : Resample n m × Fin k,
      joint law x * jointKernel r law x y = joint law y * jointKernel r law y x) ∧
    (∀ y : Resample n m × Fin k,
      (∑ x : Resample n m × Fin k, joint law x * jointKernel r law x y) = joint law y) ∧
    (∀ j : Fin k, (∑ w : Resample n m, joint law (w, j)) = bagged law j) := by
  sorry

theorem joint_coupling {n m k r t : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hr : 1 ≤ r) (hm : r ≤ m) (ht : 1 ≤ t)
    (scores : Resample n m → Fin k → ℝ) (weights : Fin k → ℝ) (hw : ∀ j, 0 < weights j)
    (beta : Option ℝ) (x : Resample n m × Fin k) :
    let law := conditional scores weights beta
    totalVariation (kernelPower (jointKernel r law) t x) (joint law) ≤
      (m : ℝ) * (1 - (r : ℝ) / (m : ℝ)) ^ t := by
  sorry

theorem conditional_refresh_ratio {n m k : ℕ} (hk : 0 < k)
    (scores : Resample n m → Fin k → ℝ) (weights : Fin k → ℝ) (hw : ∀ j, 0 < weights j)
    (beta : ℝ) (w v : Resample n m) (j : Fin k) :
    conditional scores weights (some beta) v j / conditional scores weights (some beta) w j =
      Real.exp (beta * (scores v j - scores w j)) *
        (normalizer scores weights beta w / normalizer scores weights beta v) := by
  sorry

theorem exact_autocovariance {n m r : ℕ} (hn : 0 < n) (hr : 1 ≤ r) (hm : r ≤ m)
    (t : ℕ) (g : Resample n m → ℝ) :
    covarianceAt r t g = ((Finset.univ : Finset (Fin m)).powerset.erase ∅).sum
      (fun A => eigenvalue m r A.card ^ t * mean (fun w => component g A w ^ 2)) := by
  sorry

theorem sample_mean_variance_bound {n m r L : ℕ} (hn : 0 < n)
    (hr : 1 ≤ r) (hm : r ≤ m) (hL : 1 ≤ L) (g : Resample n m → ℝ) :
    sampleMeanVariance r L g ≤
      (2 * (m : ℝ) / (r : ℝ) - 1) * mean (fun w => (g w - mean g) ^ 2) / (L : ℝ) := by
  sorry

theorem asymptotic_variance_multiplier {n m r : ℕ} (hn : 0 < n)
    (hr : 1 ≤ r) (hm : r ≤ m) (g : Resample n m → ℝ) :
    Tendsto (fun L : ℕ => (L : ℝ) * sampleMeanVariance r L g) atTop
      (𝓝 (((Finset.univ : Finset (Fin m)).powerset.erase ∅).sum fun A =>
        (1 + eigenvalue m r A.card) / (1 - eigenvalue m r A.card) *
          mean (fun w => component g A w ^ 2))) := by
  sorry

theorem cold_limit_bound {n m k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (scores : Resample n m → Fin k → ℝ) (weights : Fin k → ℝ)
    (lo beta delta : ℝ) (hlo : 0 < lo) (hw : ∀ j, lo ≤ weights j)
    (hb : 0 ≤ beta) (hd : 0 < delta) :
    totalVariation (bagged (conditional scores weights (some beta)))
        (bagged (conditional scores weights none)) ≤
      smallGapMass scores delta +
        ((∑ j : Fin k, weights j) / lo - 1) * Real.exp (-beta * delta) := by
  sorry

theorem cold_limit {n m k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (scores : Resample n m → Fin k → ℝ) (weights : Fin k → ℝ) (hw : ∀ j, 0 < weights j) :
    Tendsto (fun beta : ℝ => totalVariation (bagged (conditional scores weights (some beta)))
        (bagged (conditional scores weights none))) atTop (𝓝 0) := by
  sorry

theorem quartet_cfn_likelihood (j : Fin 3) (i : Fin 2) :
    cfnQuartet (quartetPattern i) (quartetSplit j) (quartetFidelity j) =
      quartetLikelihood j i := by
  sorry

theorem quartet_rescaling_obstruction (beta : ℝ) (hb : 0 ≤ beta) :
    bagged (conditional quartetScore (fun _ => 1) none) = quartetWinner ∧
    1/8 ≤ totalVariation
      (conditional quartetScore (fun _ => 1) (some beta) (fun i => i)) quartetWinner := by
  sorry

theorem pair_rule_matrix : pairRule = pairAcceptance := by
  sorry

theorem quartet_pair_acceptance :
    (∀ y : Fin 3, (∑ x : Fin 3, pairInvariant x * pairAcceptance x y) = pairInvariant y) ∧
    (∃ x y : Fin 3, pairInvariant x * pairAcceptance x y ≠
      pairInvariant y * pairAcceptance y x) := by
  sorry

end BootstrapChainChallenge
