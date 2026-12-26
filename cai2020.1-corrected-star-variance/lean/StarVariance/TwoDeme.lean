import StarVariance.Main
import StarVariance.TwoDemeDefs

namespace StarVariance

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem six_leaf_orbit_sizes : balancedOrders.length = 15 ∧ caterpillarOrders.length = 90 := by
  decide

theorem six_leaf_balanced_pair_counts :
    orbitTable balancedOrders balancedSplits = [3,1,1,1,2,2,1,2,2] := by decide

theorem six_leaf_caterpillar_pair_counts :
    orbitTable caterpillarOrders caterpillarSplits = [14,8,8,8,11,11,8,11,11] := by decide

/-- Exact coefficient and reachable-state backward-equation certificates. -/
theorem two_deme_certificates :
    ∀ k : Fin 7, duringCheck 6 (demeInitial k.val) (demeInitial (6-k.val)) = true := by
  decide

theorem two_deme_coefficients : demeCoefficients = explicitDemeCoefficients := by
  decide

theorem two_deme_polynomial (x : ℚ) : evalCoeff demeCoefficients x = balancedMass x := by
  rw [two_deme_coefficients]
  norm_num [evalCoeff, explicitDemeCoefficients, balancedMass, Fin.sum_univ_succ]
  <;> ring

theorem balanced_mass_gap (x : ℚ) :
    1/5-balancedMass x = (1-x^2)^3*(2-9*x^2-3*x^4)/320 := by
  unfold balancedMass
  ring

theorem finite_time_witness :
    balancedMass (1/3) = 3895/19683 ∧
    1/5-balancedMass (1/3) = 208/98415 ∧
    demeCorrelation (1/3) = 23578/98415 ∧
    0 < demeCorrelation (1/3) ∧ demeCorrelation (1/3) < 6/25 := by
  norm_num [balancedMass, demeCorrelation]

theorem exchangeable_shape_mixture (b : ℚ) :
    (fun i j => b*balancedJoint i j + (1-b)*caterpillarJoint i j) =
      correlationJoint ((1+b)/5) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [balancedJoint, caterpillarJoint, correlationJoint]
  all_goals ring

theorem star_correlation_joint : correlationJoint (6/25) = joint2 := by
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num [correlationJoint, joint2]

theorem correlation_eigenvectors (r : ℚ) :
    applyTable (crossCov (correlationJoint r)) contrast1 = (fun i => (r/3)*contrast1 i) ∧
    applyTable (crossCov (correlationJoint r)) contrast2 = (fun _ => 0) := by
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [applyTable, crossCov, correlationJoint, contrast1, contrast2, Fin.sum_univ_succ]
  all_goals ring

/-- Constant-category events after three loci require the same one-locus cell
    three times. This identity holds for every joint law, not only our model. -/
theorem three_locus_joint_general (j : Table) :
    outlierJoint 3 j constantRule3 = ∑ i, ∑ k, (j i k)^3 := by
  simp [outlierJoint, pairWalk, indicator, constantRule3, zeroCounts, inc,
    Fin.sum_univ_succ]
  <;> ring

theorem three_locus_joint_correlation (r : ℚ) :
    outlierJoint 3 (correlationJoint r) constantRule3 = (r^3+6*r^2+2)/162 := by
  rw [three_locus_joint_general]
  norm_num [correlationJoint, Fin.sum_univ_succ]
  <;> ring

theorem three_locus_joint_gap (s r : ℚ) :
    outlierJoint 3 (correlationJoint r) constantRule3 -
      outlierJoint 3 (correlationJoint s) constantRule3 =
      (r-s)*(r^2+r*s+s^2+6*(r+s))/162 := by
  rw [three_locus_joint_correlation, three_locus_joint_correlation]
  ring

/-- Exact difference between the actual covariance-row formulas. In the
    six-leaf model the common marginal and overlap-three law agree. -/
theorem finite_outlier_variance_gap :
    starVariance 6 (1/20) (1/9)
      (outlierJoint 3 joint2 constantRule3) (29/1125) -
    starVariance 6 (1/20) (1/9)
      (outlierJoint 3 (correlationJoint (demeCorrelation (1/3))) constantRule3)
      (29/1125) = 2457763055567872/2444957193623956875 := by
  rw [three_locus_pair2, three_locus_joint_correlation]
  norm_num [starVariance, varianceNumerator, demeCorrelation, balancedMass]

theorem finite_outlier_variance_strict :
    starVariance 6 (1/20) (1/9)
      (outlierJoint 3 (correlationJoint (demeCorrelation (1/3))) constantRule3)
      (29/1125) <
    starVariance 6 (1/20) (1/9)
      (outlierJoint 3 joint2 constantRule3) (29/1125) := by
  have h := finite_outlier_variance_gap
  linarith

theorem finite_outlier_biased_second_strict :
    starVariance 6 (1/20) (1/9)
      (outlierJoint 3 (correlationJoint (demeCorrelation (1/3))) constantRule3)
      (29/1125) + 605/513 <
    starVariance 6 (1/20) (1/9)
      (outlierJoint 3 joint2 constantRule3) (29/1125) + 605/513 := by
  have h := finite_outlier_variance_strict
  linarith

theorem published_g_variance_gap :
    starVariance 6 (1/20) (outlierMean 3 (gRule 3 (1/20)))
      (outlierJoint 3 joint2 (gRule 3 (1/20)))
      (outlierJoint 3 joint3 (gRule 3 (1/20))) -
    starVariance 6 (1/20) (outlierMean 3 (gRule 3 (1/20)))
      (outlierJoint 3 (correlationJoint (demeCorrelation (1/3))) (gRule 3 (1/20)))
      (outlierJoint 3 joint3 (gRule 3 (1/20))) =
        2457763055567872/2444957193623956875 := by
  simp only [published_g_three_locus_mean, published_g_three_locus_joint, three_locus_pair3]
  exact finite_outlier_variance_gap

theorem six_leaf_gene_codes : geneCodes.length = 105 := by decide

theorem six_leaf_gene_codes_nodup : geneCodes.Nodup := by decide

theorem star_gene_weight_total : (geneCodes.map (geneWeight 3 2)).sum = 225 := by decide

theorem deme_gene_weight_total : (geneCodes.map (geneWeight 11685 7894)).sum = 885735 := by decide

theorem star_full_second_numerator : fullSecondNumerator 3 2 = 18832307625 := by decide

theorem deme_full_second_numerator :
    fullSecondNumerator 11685 7894 = 1148661702486111027375 := by decide

/-- Actual source-centred second moments on the explicit whole-gene-tree laws. -/
theorem actual_second_moment_gap :
    actualSecondMoment 3 2 - actualSecondMoment 11685 7894 =
      2457763055567872/2444957193623956875 := by
  unfold actualSecondMoment
  rw [star_full_second_numerator, deme_full_second_numerator]
  norm_num

theorem actual_second_moment_strict :
    actualSecondMoment 11685 7894 < actualSecondMoment 3 2 := by
  have h := actual_second_moment_gap
  linarith

/-- All-n covariance-row consequence; sampling consistency is the stated
    background bridge from this identity to the n-leaf donor-fan process. -/
theorem all_taxa_gap_scaling (n : ℕ) (α p b2 b2' b3 : ℚ) :
    starVariance n α p b2 b3 - starVariance n α p b2' b3 =
      (((n:ℚ)-4)*((n:ℚ)-5)/2) *
        (starVariance 6 α p b2 b3 - starVariance 6 α p b2' b3) := by
  unfold starVariance varianceNumerator
  norm_num
  ring

theorem star_full_first_numerator : fullFirstNumerator 3 2 = 18984375 := by decide

theorem deme_full_first_numerator :
    fullFirstNumerator 11685 7894 = 1158137618032400625 := by decide

theorem actual_means_agree : actualMean 3 2 = 5/3 ∧ actualMean 11685 7894 = 5/3 := by
  unfold actualMean
  rw [star_full_first_numerator, deme_full_first_numerator]
  norm_num

theorem actual_variance_gap :
    actualVariance 3 2 - actualVariance 11685 7894 =
      2457763055567872/2444957193623956875 := by
  have h1 := actual_means_agree.1
  have h2 := actual_means_agree.2
  unfold actualVariance
  rw [h1,h2]
  have h := actual_second_moment_gap
  linarith

theorem actual_variance_strict : actualVariance 11685 7894 < actualVariance 3 2 := by
  have h := actual_variance_gap
  linarith

theorem all_taxa_table_variance_strict (n : ℕ) (hn : 6 ≤ n) :
    starVariance n (1/20) (1/9)
      (outlierJoint 3 (correlationJoint (demeCorrelation (1/3))) constantRule3) (29/1125) <
    starVariance n (1/20) (1/9)
      (outlierJoint 3 joint2 constantRule3) (29/1125) := by
  have hnq : (6:ℚ) ≤ (n:ℚ) := by exact_mod_cast hn
  have hfac : 0 < (((n:ℚ)-4)*((n:ℚ)-5)/2) :=
    div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  have hgap := all_taxa_gap_scaling n (1/20) (1/9)
    (outlierJoint 3 joint2 constantRule3)
    (outlierJoint 3 (correlationJoint (demeCorrelation (1/3))) constantRule3) (29/1125)
  rw [finite_outlier_variance_gap] at hgap
  have hp : 0 < (((n:ℚ)-4)*((n:ℚ)-5)/2) *
      (2457763055567872/2444957193623956875 : ℚ) := mul_pos hfac (by norm_num)
  linarith

end StarVariance
