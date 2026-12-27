module

public import StarVariance.Moments
public import StarVariance.Main
public import StarVariance.TwoDeme
public import StarVariance.Series
public import StarVariance.Flow
public import StarVariance.Recursion
public import StarVariance.Energy
public import StarVariance.Contrast
public import StarVariance.Blocks
public import StarVariance.Repeat
public import StarVariance.Mass
public import StarVariance.Tails
public import StarVariance.Witness
public import StarVariance.Observable

@[expose] public section
namespace StarVarianceChallenge
open StarVariance Filter Topology

theorem expect_sum {Ω I : Type*} [Fintype Ω] [Fintype I]
    (w : Ω → ℚ) (f : I → Ω → ℚ) :
    expect w (fun ω => ∑ i, f i ω) = ∑ i, expect w (f i) := by
  exact StarVariance.expect_sum w f

theorem expect_add {Ω : Type*} [Fintype Ω] (w f g : Ω → ℚ) :
    expect w (fun ω => f ω + g ω) = expect w f + expect w g := by
  exact StarVariance.expect_add w f g

theorem expect_smul {Ω : Type*} [Fintype Ω] (w f : Ω → ℚ) (c : ℚ) :
    expect w (fun ω => c*f ω) = c*expect w f := by
  exact StarVariance.expect_smul w f c

theorem expect_const {Ω : Type*} [Fintype Ω] (w : Ω → ℚ)
    (hw : (∑ ω, w ω) = 1) (c : ℚ) : expect w (fun _ => c) = c := by
  exact StarVariance.expect_const w hw c

theorem expect_center_square {Ω : Type*} [Fintype Ω]
    (w X : Ω → ℚ) (hw : (∑ ω, w ω) = 1) (c : ℚ) :
    expect w (fun ω => (X ω-c)^2) =
      expect w (fun ω => (X ω)^2) - 2*c*expect w X + c^2 := by
  exact StarVariance.expect_center_square w X hw c

theorem indicator_sum_mean {Ω I : Type*} [Fintype Ω] [Fintype I]
    (w : Ω → ℚ) (Y : I → Ω → ℚ) (p : ℚ)
    (hmean : ∀ i, expect w (Y i) = p) :
    expect w (fun ω => ∑ i, Y i ω) = (Fintype.card I : ℚ)*p := by
  exact StarVariance.indicator_sum_mean w Y p hmean

theorem indicator_sum_second {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
    (w : Ω → ℚ) (Y : I → Ω → ℚ) (p c2 c3 b2 b3 : ℚ)
    (hindicator : ∀ i ω, (Y i ω)^2 = Y i ω)
    (hmean : ∀ i, expect w (Y i) = p)
    (hrow : ∀ i, (∑ j, if j=i then 0 else expect w (fun ω => Y i ω*Y j ω)) =
      ((Fintype.card I : ℚ)-1)*p^2 + c2*(b2-p^2) + c3*(b3-p^2)) :
    expect w (fun ω => (∑ i, Y i ω)^2) =
      (Fintype.card I : ℚ) *
        (p + ((Fintype.card I : ℚ)-1)*p^2 + c2*(b2-p^2) + c3*(b3-p^2)) := by
  exact StarVariance.indicator_sum_second w Y p c2 c3 b2 b3 hindicator hmean hrow

theorem finite_indicator_variance {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
    (w : Ω → ℚ) (Y : I → Ω → ℚ) (p c2 c3 b2 b3 : ℚ)
    (_hw_nonneg : ∀ ω, 0 ≤ w ω) (hw : (∑ ω, w ω)=1)
    (hindicator : ∀ i ω, (Y i ω)^2 = Y i ω)
    (hmean : ∀ i, expect w (Y i)=p)
    (hrow : ∀ i, (∑ j, if j=i then 0 else expect w (fun ω => Y i ω*Y j ω)) =
      ((Fintype.card I : ℚ)-1)*p^2 + c2*(b2-p^2) + c3*(b3-p^2)) :
    expect w (fun ω => ((∑ i, Y i ω) - (Fintype.card I : ℚ)*p)^2) =
      (Fintype.card I : ℚ)*varianceNumerator c2 c3 p b2 b3 := by
  exact StarVariance.finite_indicator_variance w Y p c2 c3 b2 b3 _hw_nonneg hw hindicator hmean hrow

theorem finite_indicator_biased_second {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
    (w : Ω → ℚ) (Y : I → Ω → ℚ) (p c2 c3 b2 b3 α : ℚ)
    (_hw_nonneg : ∀ ω, 0 ≤ w ω) (hw : (∑ ω, w ω)=1)
    (hindicator : ∀ i ω, (Y i ω)^2 = Y i ω)
    (hmean : ∀ i, expect w (Y i)=p)
    (hrow : ∀ i, (∑ j, if j=i then 0 else expect w (fun ω => Y i ω*Y j ω)) =
      ((Fintype.card I : ℚ)-1)*p^2 + c2*(b2-p^2) + c3*(b3-p^2)) :
    expect w (fun ω => ((∑ i, Y i ω) - (Fintype.card I : ℚ)*α)^2) =
      (Fintype.card I : ℚ) * (varianceNumerator c2 c3 p b2 b3 +
        (Fintype.card I : ℚ)*(p-α)^2) := by
  exact StarVariance.finite_indicator_biased_second w Y p c2 c3 b2 b3 α _hw_nonneg hw hindicator hmean hrow

theorem overlap0_counts : countTable 8 r0 =
    [176400,176400,176400,176400,176400,176400,176400,176400,176400] := by
  exact StarVariance.overlap0_counts

theorem overlap1_counts : countTable 7 r1 =
    [6300,6300,6300,6300,6300,6300,6300,6300,6300] := by
  exact StarVariance.overlap1_counts

theorem overlap2_counts : countTable 6 r2 =
    [444,228,228,228,336,336,228,336,336] := by
  exact StarVariance.overlap2_counts

theorem overlap3_counts : countTable 5 r3 =
    [36,12,12,12,36,12,12,12,36] := by
  exact StarVariance.overlap3_counts

theorem history_totals :
    histories 5 = 180 ∧ histories 6 = 2700 ∧
    histories 7 = 56700 ∧ histories 8 = 1587600 := by
  exact StarVariance.history_totals

theorem overlap0_law : computedLaw 8 r0 = joint0 := by
  exact StarVariance.overlap0_law

theorem overlap1_law : computedLaw 7 r1 = joint0 := by
  exact StarVariance.overlap1_law

theorem overlap2_law : computedLaw 6 r2 = joint2 := by
  exact StarVariance.overlap2_law

theorem overlap3_law : computedLaw 5 r3 = joint3 := by
  exact StarVariance.overlap3_law

theorem source_overlap2_incorrect : joint2 ≠ sourceJoint2 := by
  exact StarVariance.source_overlap2_incorrect

theorem source_overlap3_incorrect : joint3 ≠ sourceJoint3 := by
  exact StarVariance.source_overlap3_incorrect

theorem joint2_rows (i : Fin 3) : (∑ j, joint2 i j) = 1/3 := by
  exact StarVariance.joint2_rows i

theorem joint3_rows (i : Fin 3) : (∑ j, joint3 i j) = 1/3 := by
  exact StarVariance.joint3_rows i

theorem joint2_nonneg (i j : Fin 3) : 0 ≤ joint2 i j := by
  exact StarVariance.joint2_nonneg i j

theorem joint3_nonneg (i j : Fin 3) : 0 ≤ joint3 i j := by
  exact StarVariance.joint3_nonneg i j

theorem marginal_eigenvectors :
    applyTable multinomialCov contrast1 = (fun i => (1/3)*contrast1 i) ∧
    applyTable multinomialCov contrast2 = (fun i => (1/3)*contrast2 i) := by
  exact StarVariance.marginal_eigenvectors

theorem overlap2_eigenvectors :
    applyTable (crossCov joint2) contrast1 = (fun i => (2/25)*contrast1 i) ∧
    applyTable (crossCov joint2) contrast2 = (fun _ => 0) := by
  exact StarVariance.overlap2_eigenvectors

theorem overlap3_eigenvectors :
    applyTable (crossCov joint3) contrast1 = (fun i => (2/15)*contrast1 i) ∧
    applyTable (crossCov joint3) contrast2 = (fun i => (2/15)*contrast2 i) := by
  exact StarVariance.overlap3_eigenvectors

theorem contrast_geometry :
    (∑ i, contrast1 i * contrast2 i) = 0 ∧
    (∑ i, (contrast1 i)^2) = 6 ∧ (∑ i, (contrast2 i)^2) = 2 := by
  exact StarVariance.contrast_geometry

theorem canonical_correlations :
    (2/25 : ℚ)/(1/3) = 6/25 ∧ (2/15 : ℚ)/(1/3) = 2/5 := by
  exact StarVariance.canonical_correlations

theorem overlap2_flag_factorization (i j : Fin 3) :
    joint2 i j = flagJoint (flag i) (flag j) * withinFlag i * withinFlag j := by
  exact StarVariance.overlap2_flag_factorization i j

theorem overlap3_refresh_factorization (i j : Fin 3) :
    joint3 i j = (if i = j then 2/15 else 0) + 1/15 := by
  exact StarVariance.overlap3_refresh_factorization i j

theorem singleWalk_const (m : ℕ) (p : Fin 3 → ℚ)
    (hp : (∑ i, p i) = 1) (a : Counts) (c : ℚ) :
    singleWalk p (fun _ => c) m a = c := by
  exact StarVariance.singleWalk_const m p hp a c

theorem pairWalk_const (m : ℕ) (j : Table)
    (hj : (∑ i, ∑ k, j i k) = 1) (a b : Counts) (c : ℚ) :
    pairWalk j (fun _ _ => c) m a b = c := by
  exact StarVariance.pairWalk_const m j hj a b c

theorem pairWalk_add (m : ℕ) (j : Table)
    (f g : Counts → Counts → ℚ) (a b : Counts) :
    pairWalk j (fun x y => f x y + g x y) m a b =
      pairWalk j f m a b + pairWalk j g m a b := by
  exact StarVariance.pairWalk_add m j f g a b

theorem pairWalk_nonneg (m : ℕ) (j : Table)
    (hj : ∀ i k, 0 ≤ j i k) (f : Counts → Counts → ℚ)
    (hf : ∀ x y, 0 ≤ f x y) (a b : Counts) : 0 ≤ pairWalk j f m a b := by
  exact StarVariance.pairWalk_nonneg m j hj f hf a b

theorem pairWalk_marginal (m : ℕ) (j : Table) (p : Fin 3 → ℚ)
    (hj : ∀ i, (∑ k, j i k) = p i) (f : Counts → ℚ) (a b : Counts) :
    pairWalk j (fun x _ => f x) m a b = singleWalk p f m a := by
  exact StarVariance.pairWalk_marginal m j p hj f a b

theorem pairWalk_product (m : ℕ) (p q : Fin 3 → ℚ)
    (f g : Counts → ℚ) (a b : Counts) :
    pairWalk (fun i k => p i*q k) (fun x y => f x*g y) m a b =
      singleWalk p f m a * singleWalk q g m b := by
  exact StarVariance.pairWalk_product m p q f g a b

theorem independent_outliers (m : ℕ) (rule : Counts → Bool) :
    outlierJoint m joint0 rule = (outlierMean m rule)^2 := by
  exact StarVariance.independent_outliers m rule

theorem overlap2_marginal (m : ℕ) (rule : Counts → Bool) :
    pairWalk joint2 (fun a _ => indicator rule a) m zeroCounts zeroCounts =
      outlierMean m rule := by
  exact StarVariance.overlap2_marginal m rule

theorem overlap3_marginal (m : ℕ) (rule : Counts → Bool) :
    pairWalk joint3 (fun a _ => indicator rule a) m zeroCounts zeroCounts =
      outlierMean m rule := by
  exact StarVariance.overlap3_marginal m rule

theorem overlap3_refresh_step (m : ℕ) (f : Counts → Counts → ℚ) (a b : Counts) :
    pairWalk joint3 f (m+1) a b =
      (2/15)*(∑ i, pairWalk joint3 f m (inc a i) (inc b i)) +
      (1/15)*(∑ i, ∑ k, pairWalk joint3 f m (inc a i) (inc b k)) := by
  exact StarVariance.overlap3_refresh_step m f a b

theorem pearson_symmetric (m : ℕ) (t : ℚ) : SymmetricRule (pearsonRule m t) := by
  exact StarVariance.pearson_symmetric m t

theorem g_symmetric (m : ℕ) (α : ℚ) : SymmetricRule (gRule m α) := by
  exact StarVariance.g_symmetric m α

theorem three_locus_g_rule (a b c : ℕ) (h : a+b+c=3) :
    gRule 3 (1/20) ![a,b,c] = constantRule3 ![a,b,c] := by
  exact StarVariance.three_locus_g_rule a b c h

theorem three_locus_pearson_iff (a b c : ℕ) (h : a+b+c=3)
    (t : ℚ) (ht : 2 ≤ t) (ht6 : t < 6) :
    3*((a:ℚ)^2+(b:ℚ)^2+(c:ℚ)^2)-9 > 3*t ↔ a=3 ∨ b=3 ∨ c=3 := by
  exact StarVariance.three_locus_pearson_iff a b c h t ht ht6

theorem published_g_three_locus_mean : outlierMean 3 (gRule 3 (1/20)) = 1/9 := by
  exact StarVariance.published_g_three_locus_mean

theorem published_g_three_locus_joint (j : Table) :
    outlierJoint 3 j (gRule 3 (1/20)) = outlierJoint 3 j constantRule3 := by
  exact StarVariance.published_g_three_locus_joint j

theorem three_locus_mean : outlierMean 3 constantRule3 = 1/9 := by
  exact StarVariance.three_locus_mean

theorem three_locus_pair2 : outlierJoint 3 joint2 constantRule3 = 18433/1265625 := by
  exact StarVariance.three_locus_pair2

theorem three_locus_pair3 : outlierJoint 3 joint3 constantRule3 = 29/1125 := by
  exact StarVariance.three_locus_pair3

theorem second_moment_decomposition (N c2 c3 α p b2 b3 : ℚ) :
    secondNumerator N c2 c3 α p b2 b3 =
      varianceNumerator c2 c3 p b2 b3 + N*(p-α)^2 := by
  exact StarVariance.second_moment_decomposition N c2 c3 α p b2 b3

theorem normalized_second_moment (N c2 c3 α p b2 b3 : ℚ) :
    secondNumerator N c2 c3 α p b2 b3 / (α*(1-α)) =
      varianceNumerator c2 c3 p b2 b3 / (α*(1-α)) +
        N*(p-α)^2 / (α*(1-α)) := by
  exact StarVariance.normalized_second_moment N c2 c3 α p b2 b3

theorem calibrated_variance (n : ℕ) (α v2 v3 : ℚ) (hα : α ≠ 0) (hα1 : α ≠ 1) :
    starVariance n α α (α^2+v2) (α^2+v3) =
      1 + (3*((n:ℚ)-4)*((n:ℚ)-5)*v2 + 4*((n:ℚ)-4)*v3)/(α*(1-α)) := by
  exact StarVariance.calibrated_variance n α v2 v3 hα hα1

theorem first_series_coefficient_gaps :
    (1/2 : ℚ)*((6/25)^2-(2/11)^2) = 928/75625 ∧
    (2/5 : ℚ)^2-(11/35)^2 = 3/49 := by
  exact StarVariance.first_series_coefficient_gaps

theorem six_leaf_orbit_sizes : balancedOrders.length = 15 ∧ caterpillarOrders.length = 90 := by
  exact StarVariance.six_leaf_orbit_sizes

theorem six_leaf_balanced_pair_counts :
    orbitTable balancedOrders balancedSplits = [3,1,1,1,2,2,1,2,2] := by
  exact StarVariance.six_leaf_balanced_pair_counts

theorem six_leaf_caterpillar_pair_counts :
    orbitTable caterpillarOrders caterpillarSplits = [14,8,8,8,11,11,8,11,11] := by
  exact StarVariance.six_leaf_caterpillar_pair_counts

theorem two_deme_certificates :
    ∀ k : Fin 7, duringCheck 6 (demeInitial k.val) (demeInitial (6-k.val)) = true := by
  exact StarVariance.two_deme_certificates

theorem two_deme_coefficients : demeCoefficients = explicitDemeCoefficients := by
  exact StarVariance.two_deme_coefficients

theorem two_deme_polynomial (x : ℚ) : evalCoeff demeCoefficients x = balancedMass x := by
  exact StarVariance.two_deme_polynomial x

theorem balanced_mass_gap (x : ℚ) :
    1/5-balancedMass x = (1-x^2)^3*(2-9*x^2-3*x^4)/320 := by
  exact StarVariance.balanced_mass_gap x

theorem finite_time_witness :
    balancedMass (1/3) = 3895/19683 ∧
    1/5-balancedMass (1/3) = 208/98415 ∧
    demeCorrelation (1/3) = 23578/98415 ∧
    0 < demeCorrelation (1/3) ∧ demeCorrelation (1/3) < 6/25 := by
  exact StarVariance.finite_time_witness

theorem exchangeable_shape_mixture (b : ℚ) :
    (fun i j => b*balancedJoint i j + (1-b)*caterpillarJoint i j) =
      correlationJoint ((1+b)/5) := by
  exact StarVariance.exchangeable_shape_mixture b

theorem star_correlation_joint : correlationJoint (6/25) = joint2 := by
  exact StarVariance.star_correlation_joint

theorem correlation_eigenvectors (r : ℚ) :
    applyTable (crossCov (correlationJoint r)) contrast1 = (fun i => (r/3)*contrast1 i) ∧
    applyTable (crossCov (correlationJoint r)) contrast2 = (fun _ => 0) := by
  exact StarVariance.correlation_eigenvectors r

theorem three_locus_joint_general (j : Table) :
    outlierJoint 3 j constantRule3 = ∑ i, ∑ k, (j i k)^3 := by
  exact StarVariance.three_locus_joint_general j

theorem three_locus_joint_correlation (r : ℚ) :
    outlierJoint 3 (correlationJoint r) constantRule3 = (r^3+6*r^2+2)/162 := by
  exact StarVariance.three_locus_joint_correlation r

theorem three_locus_joint_gap (s r : ℚ) :
    outlierJoint 3 (correlationJoint r) constantRule3 -
      outlierJoint 3 (correlationJoint s) constantRule3 =
      (r-s)*(r^2+r*s+s^2+6*(r+s))/162 := by
  exact StarVariance.three_locus_joint_gap s r

theorem finite_outlier_variance_gap :
    starVariance 6 (1/20) (1/9)
      (outlierJoint 3 joint2 constantRule3) (29/1125) -
    starVariance 6 (1/20) (1/9)
      (outlierJoint 3 (correlationJoint (demeCorrelation (1/3))) constantRule3)
      (29/1125) = 2457763055567872/2444957193623956875 := by
  exact StarVariance.finite_outlier_variance_gap

theorem finite_outlier_variance_strict :
    starVariance 6 (1/20) (1/9)
      (outlierJoint 3 (correlationJoint (demeCorrelation (1/3))) constantRule3)
      (29/1125) <
    starVariance 6 (1/20) (1/9)
      (outlierJoint 3 joint2 constantRule3) (29/1125) := by
  exact StarVariance.finite_outlier_variance_strict

theorem finite_outlier_biased_second_strict :
    starVariance 6 (1/20) (1/9)
      (outlierJoint 3 (correlationJoint (demeCorrelation (1/3))) constantRule3)
      (29/1125) + 605/513 <
    starVariance 6 (1/20) (1/9)
      (outlierJoint 3 joint2 constantRule3) (29/1125) + 605/513 := by
  exact StarVariance.finite_outlier_biased_second_strict

theorem published_g_variance_gap :
    starVariance 6 (1/20) (outlierMean 3 (gRule 3 (1/20)))
      (outlierJoint 3 joint2 (gRule 3 (1/20)))
      (outlierJoint 3 joint3 (gRule 3 (1/20))) -
    starVariance 6 (1/20) (outlierMean 3 (gRule 3 (1/20)))
      (outlierJoint 3 (correlationJoint (demeCorrelation (1/3))) (gRule 3 (1/20)))
      (outlierJoint 3 joint3 (gRule 3 (1/20))) =
        2457763055567872/2444957193623956875 := by
  exact StarVariance.published_g_variance_gap

theorem six_leaf_gene_codes : geneCodes.length = 105 := by
  exact StarVariance.six_leaf_gene_codes

theorem six_leaf_gene_codes_nodup : geneCodes.Nodup := by
  exact StarVariance.six_leaf_gene_codes_nodup

theorem star_gene_weight_total : (geneCodes.map (geneWeight 3 2)).sum = 225 := by
  exact StarVariance.star_gene_weight_total

theorem deme_gene_weight_total : (geneCodes.map (geneWeight 11685 7894)).sum = 885735 := by
  exact StarVariance.deme_gene_weight_total

theorem star_full_second_numerator : fullSecondNumerator 3 2 = 18832307625 := by
  exact StarVariance.star_full_second_numerator

theorem deme_full_second_numerator :
    fullSecondNumerator 11685 7894 = 1148661702486111027375 := by
  exact StarVariance.deme_full_second_numerator

theorem actual_second_moment_gap :
    actualSecondMoment 3 2 - actualSecondMoment 11685 7894 =
      2457763055567872/2444957193623956875 := by
  exact StarVariance.actual_second_moment_gap

theorem actual_second_moment_strict :
    actualSecondMoment 11685 7894 < actualSecondMoment 3 2 := by
  exact StarVariance.actual_second_moment_strict

theorem all_taxa_gap_scaling (n : ℕ) (α p b2 b2' b3 : ℚ) :
    starVariance n α p b2 b3 - starVariance n α p b2' b3 =
      (((n:ℚ)-4)*((n:ℚ)-5)/2) *
        (starVariance 6 α p b2 b3 - starVariance 6 α p b2' b3) := by
  exact StarVariance.all_taxa_gap_scaling n α p b2 b2' b3

theorem star_full_first_numerator : fullFirstNumerator 3 2 = 18984375 := by
  exact StarVariance.star_full_first_numerator

theorem deme_full_first_numerator :
    fullFirstNumerator 11685 7894 = 1158137618032400625 := by
  exact StarVariance.deme_full_first_numerator

theorem actual_means_agree : actualMean 3 2 = 5/3 ∧ actualMean 11685 7894 = 5/3 := by
  exact StarVariance.actual_means_agree

theorem actual_variance_gap :
    actualVariance 3 2 - actualVariance 11685 7894 =
      2457763055567872/2444957193623956875 := by
  exact StarVariance.actual_variance_gap

theorem actual_variance_strict : actualVariance 11685 7894 < actualVariance 3 2 := by
  exact StarVariance.actual_variance_strict

theorem all_taxa_table_variance_strict (n : ℕ) (hn : 6 ≤ n) :
    starVariance n (1/20) (1/9)
      (outlierJoint 3 (correlationJoint (demeCorrelation (1/3))) constantRule3) (29/1125) <
    starVariance n (1/20) (1/9)
      (outlierJoint 3 joint2 constantRule3) (29/1125) := by
  exact StarVariance.all_taxa_table_variance_strict n hn

theorem hermiteTerm_nonneg (a : ℕ → ℝ) (rho : ℝ) (hrho : 0 ≤ rho) (k : ℕ) :
    0 ≤ hermiteTerm a rho k := by
  exact StarVariance.hermiteTerm_nonneg a rho hrho k

theorem hermiteTerm_mono (a : ℕ → ℝ) {s r : ℝ}
    (hs : 0 ≤ s) (hsr : s ≤ r) (k : ℕ) :
    hermiteTerm a s k ≤ hermiteTerm a r k := by
  exact StarVariance.hermiteTerm_mono a hs hsr k

theorem hermiteTerm_zero (a : ℕ → ℝ) (rho : ℝ) :
    hermiteTerm a rho 0 = (a 0) ^ 2 / 2 * rho ^ 2 := by
  exact StarVariance.hermiteTerm_zero a rho

theorem hermite_series_gap (a : ℕ → ℝ) {s r Cs Cr : ℝ}
    (hs : 0 ≤ s) (hsr : s ≤ r)
    (hS : HasSum (hermiteTerm a s) Cs)
    (hR : HasSum (hermiteTerm a r) Cr) :
    (a 0) ^ 2 / 2 * (r ^ 2 - s ^ 2) ≤ Cr - Cs := by
  exact StarVariance.hermite_series_gap a hs hsr hS hR

theorem hermite_series_strict (a : ℕ → ℝ) {s r Cs Cr : ℝ}
    (hs : 0 ≤ s) (hsr : s < r) (ha : 0 < a 0)
    (hS : HasSum (hermiteTerm a s) Cs)
    (hR : HasSum (hermiteTerm a r) Cr) : Cs < Cr := by
  exact StarVariance.hermite_series_strict a hs hsr ha hS hR

theorem radial_tail_certificate (a : ℕ → ℝ) {c s r Cs Cr : ℝ}
    (hc : 0 < c) (hs : 0 ≤ s) (hsr : s < r)
    (ha : a 0 = (c / 2) * Real.exp (-c / 2))
    (hS : HasSum (hermiteTerm a s) Cs)
    (hR : HasSum (hermiteTerm a r) Cr) :
    ((c / 2) * Real.exp (-c / 2)) ^ 2 / 2 * (r ^ 2 - s ^ 2) ≤ Cr - Cs ∧
      Cs < Cr := by
  exact StarVariance.radial_tail_certificate a hc hs hsr ha hS hR

theorem unique_curve (q b : ℝ) (u f g : Curve)
    (hf : backward q b u f) (hg : backward q b u g) : f = g := by
  exact StarVariance.unique_curve q b u f g hf hg

theorem forest_solution (k : ℕ) (a b : List Shape) (f : Curve)
    (h : duringCheck k a b = true) : forestLaw k a b f ↔ f = spectral (during k a b) := by
  exact StarVariance.forest_solution k a b f h

theorem rank_one_step (m : ℕ) (r : ℚ) (f : Reward) :
    couple (m+1) r f = couple m r (smooth f) + r/2 * couple m r (tilt f) := by
  exact StarVariance.rank_one_step m r f

theorem score_step (m : ℕ) (f : Reward) :
    degreeOne (m+1) f = degreeOne m (smooth f) + avg m (tilt f) ∧
    degreeTwo (m+1) f = degreeTwo m (smooth f) + 2 * degreeOne m (tilt f) := by
  exact StarVariance.score_step m f

theorem mean_le_couple (m : ℕ) (r : ℚ) (hr : 0 ≤ r) (f : Reward) :
    avg m f ^2 ≤ couple m r f := by
  exact StarVariance.mean_le_couple m r hr f

theorem first_bound (m : ℕ) (f : Reward) (s r t : ℚ) (hs : 0 ≤ s) (he : s ≤ r) :
    (r-s)/2 * (2*t*degreeOne m f - m*t^2) ≤ couple m r f - couple m s f := by
  exact StarVariance.first_bound m f s r t hs he

theorem energy_bound (m : ℕ) (f : Reward) (s r t : ℚ) (hs : 0 ≤ s) (he : s ≤ r) :
    (r^2-s^2)/4 * (2*t*degreeTwo m f - 2*m*(m-1:ℚ)*t^2) ≤
      couple m r f - couple m s f := by
  exact StarVariance.energy_bound m f s r t hs he

theorem energy_gap (m : ℕ) (hm : 0 < m) (f : Reward) (s r b : ℚ)
    (hs : 0 ≤ s) (he : s ≤ r) (hb : 0 ≤ b) (hg : m*b ≤ degreeTwo m f) :
    (r^2-s^2)/8 * b^2 ≤ couple m r f - couple m s f := by
  exact StarVariance.energy_gap m hm f s r b hs he hb hg

theorem radial_score (m : ℕ) (f : Reward)
    (h : ∀ x (e : Equiv.Perm (Fin 3)), f (x ∘ e) = f x) :
    degreeTwo m f = avg m (fun x => pearsonExcess m x * f x) := by
  exact StarVariance.radial_score m f h

theorem pearson_lower (m : ℕ) (t : ℚ) :
    m * ((t-2)*prob m t) ≤ degreeTwo m (reject m t) := by
  exact StarVariance.pearson_lower m t

theorem moments (m : ℕ) :
    avg m (score m) = 0 ∧ avg m (fun x => (score m x)^2) = 2*m ∧
    avg m (fun x => (score m x)^4) = 12*(m:ℚ)^2-6*m := by
  exact StarVariance.moments m

theorem tail_mass (m : ℕ) (hm : 0 < m) :
    ∃ ε : ℚ, (ε = 1 ∨ ε = -1) ∧ 1/24 ≤ avg m (tail ε m m) := by
  exact StarVariance.tail_mass m hm

theorem independent_blocks (n k : ℕ) (ε : ℚ) (e : ε = 1 ∨ ε = -1)
    (h : 1/24 ≤ avg n (tail ε n n)) :
    (1/24:ℚ)^k ≤ avg (k*n) (tail ε ((k:ℚ)^2*n) (k*n)) := by
  exact StarVariance.independent_blocks n k ε e h

theorem positive_mass (m k : ℕ) (t : ℚ) (ht : 2 < t)
    (hk : 4*t ≤ k) (hm : k ≤ m) : (1/72:ℚ)^k ≤ prob m t := by
  exact StarVariance.positive_mass m k t ht hk hm

theorem cutoff_interval : 5 ≤ calibratedCut ∧ calibratedCut ≤ 6 := by
  exact StarVariance.cutoff_interval

theorem threshold_signal (m : ℕ) (c : ℝ) (hm : 24 ≤ m) (hc : 5 ≤ c) (hc' : c ≤ 6) :
    m * (3*(1/72:ℚ)^24) ≤ degreeTwo m (indicator (pearson m c)) := by
  exact StarVariance.threshold_signal m c hm hc hc'

theorem pearson_gap (m : ℕ) (c : ℝ) (hm : 24 ≤ m) (hc : 5 ≤ c) (hc' : c ≤ 6)
    (s r : ℚ) (hs : 0 ≤ s) (he : s ≤ r) :
    (r^2-s^2)/8 * (3*(1/72:ℚ)^24)^2 ≤
      outlierJoint m (correlationJoint r) (pearson m c) -
      outlierJoint m (correlationJoint s) (pearson m c) := by
  exact StarVariance.pearson_gap m c hm hc hc' s r hs he

theorem uniform_gap (n m : ℕ) (hn : 6 ≤ n) (hm : 24 ≤ m)
    (s r : ℚ) (hs : 0 ≤ s) (he : s < r) (c : ℝ) (hc : 5 ≤ c) (hc' : c ≤ 6) :
    0 < minimumGap n s r ∧ minimumGap n s r ≤ tableVar n m r c - tableVar n m s c := by
  exact StarVariance.uniform_gap n m hn hm s r hs he c hc hc'

theorem continuous_law (f : Curve) : isNetworkMass f ↔ f = spectral demeCoefficients := by
  exact StarVariance.continuous_law f

theorem at_log_three (f : Curve) (h : isNetworkMass f) :
    f (Real.log 3) = (3895:ℝ)/19683 ∧ (1 + f (Real.log 3))/5 = (23578:ℝ)/98415 := by
  exact StarVariance.at_log_three f h

theorem separation (n m : ℕ) (hn : 6 ≤ n) (hm : 24 ≤ m) :
    0 < minimumGap n (demeCorrelation (1/3)) (6/25) ∧
    minimumGap n (demeCorrelation (1/3)) (6/25) ≤
      tableVar n m (6/25) calibratedCut - tableVar n m (demeCorrelation (1/3)) calibratedCut := by
  exact StarVariance.separation n m hn hm

theorem limiting_variance (n : ℕ) (hn : 6 ≤ n) (star fan : ℝ)
    (hstar : Tendsto (fun m => (tableVar n m (6/25) calibratedCut : ℝ)) atTop (𝓝 star))
    (hfan : Tendsto (fun m => (tableVar n m (demeCorrelation (1/3)) calibratedCut : ℝ))
      atTop (𝓝 fan)) : fan < star := by
  exact StarVariance.limiting_variance n hn star fan hstar hfan

theorem measured_table {Ω I : Type*} [Fintype Ω] [Fintype I] {n m : ℕ} {r : ℚ} {c : ℝ}
    (e : Experiment Ω I n m r c) : measured e = tableVar n m r c := by
  exact StarVariance.measured_table e

theorem observed_gap {Ω Λ I : Type*} [Fintype Ω] [Fintype Λ] [Fintype I]
    {n m : ℕ} (hn : 6 ≤ n) (hm : 24 ≤ m)
    (a : Experiment Ω I n m (6/25) calibratedCut)
    (b : Experiment Λ I n m (demeCorrelation (1/3)) calibratedCut) :
    0 < minimumGap n (demeCorrelation (1/3)) (6/25) ∧
    minimumGap n (demeCorrelation (1/3)) (6/25) ≤ measured a - measured b := by
  exact StarVariance.observed_gap hn hm a b

end StarVarianceChallenge
