import ThreeTaxonNewton.Analysis

noncomputable section
namespace ThreeTaxonNewton
open Set

/-- The numerator decreases throughout a neighbourhood containing the first root. -/
theorem numeratorSlope_neg_first {x : ℝ} (hx : x ∈ Icc 0 (1/10)) :
    numeratorSlope x < 0 := by
  have hcube : x^3 ≤ x^2 := by
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1-x by linarith [hx.2])]
  unfold numeratorSlope
  nlinarith [sq_nonneg x, hx.2]

/-- A separate rational interval certifies a second decreasing crossing. -/
theorem numeratorSlope_neg_third {x : ℝ} (hx : x ∈ Icc (17/20) (43/50)) :
    numeratorSlope x < 0 := by
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have hcube : x^3 ≤ (43/50 : ℝ)^3 := by gcongr <;> linarith [hx.2]
  have hsq : (17/20 : ℝ)^2 ≤ x^2 := by gcongr <;> linarith [hx.1]
  unfold numeratorSlope
  nlinarith [hx.2]

theorem numerator_anti_first : StrictAntiOn numerator (Icc (83/1000) (21/250)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) numerator_continuous.continuousOn
  intro x hx
  have hxi : x ∈ Ioo (83/1000 : ℝ) (21/250) := by
    simpa only [interior_Icc] using hx
  rw [(hasDerivAt_numerator x).deriv]
  apply numeratorSlope_neg_first
  constructor <;> linarith [hxi.1,hxi.2]

theorem numerator_anti_third : StrictAntiOn numerator (Icc (17/20) (43/50)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) numerator_continuous.continuousOn
  intro x hx
  rw [(hasDerivAt_numerator x).deriv]
  apply numeratorSlope_neg_third
  exact interior_subset hx

/-- Four strictly interior sign witnesses; the low/high crossings are maxima. -/
theorem rational_signs :
    0 < numerator (83/1000) ∧ numerator (21/250) < 0 ∧
    0 < numerator (17/20) ∧ numerator (43/50) < 0 := by
  norm_num [numerator]

theorem first_root : ∃ r ∈ Ioo (83/1000) (21/250), numerator r = 0 := by
  exact root_between (by norm_num) rational_signs.1 rational_signs.2.1

theorem third_root : ∃ r ∈ Ioo (17/20) (43/50), numerator r = 0 := by
  exact root_between (by norm_num) rational_signs.2.2.1 rational_signs.2.2.2

/-- Every point in the first bracket has a common explicit rational upper bound. -/
theorem first_interval_upper {x : ℝ} (hx : x ∈ Icc (83/1000) (21/250)) :
    scaledLikelihood x ≤ firstPeakUpper := by
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have hx1 : x ≤ 1 := by linarith [hx.2]
  obtain ⟨h₁,h₂,h₃⟩ := factors_pos ⟨hx0,hx1⟩
  have h₁b : 0 < q₁ (21/250) := by norm_num [q₁]
  have h₂b : 0 < q₂ (21/250) := by norm_num [q₂]
  have h₃a : 0 < q₃ (83/1000) := by norm_num [q₃]
  have hq₁ : q₁ x ≤ q₁ (21/250) := by
    unfold q₁
    nlinarith [mul_nonneg (show 0 ≤ (21/250 : ℝ)-x by linarith [hx.2])
      (show 0 ≤ (21/250 : ℝ)+x by linarith)]
  have hq₂ : q₂ x ≤ q₂ (21/250) := by
    unfold q₂
    nlinarith [mul_nonneg (show 0 ≤ (21/250 : ℝ)-x by linarith [hx.2])
      (show 0 ≤ 217-84*((21/250 : ℝ)+x) by linarith)]
  have hq₃ : q₃ x ≤ q₃ (83/1000) := by
    unfold q₃
    linarith [hx.1]
  unfold scaledLikelihood firstPeakUpper
  gcongr <;> first | assumption | positivity

/-- An exact comparison of rational powers, not a floating-point likelihood comparison. -/
theorem exact_height_gap : firstPeakUpper < scaledLikelihood (17/20) := by
  norm_num [firstPeakUpper, scaledLikelihood, q₁, q₂, q₃]

/-- There are two distinct strict local maxima on an actual three-taxon tree,
with no zero-length or infinite-length edge. -/
theorem two_interior_peaks : ∃ r s : ℝ,
    StrictPeak likelihood (83/1000) (21/250) r ∧
    StrictPeak likelihood (17/20) (43/50) s ∧ r < s := by
  obtain ⟨r,hr,hzr⟩ := first_root
  obtain ⟨s,hs,hzs⟩ := third_root
  refine ⟨r,s,actual_peak (peak_from_root (by norm_num) (by norm_num)
    hr hzr numerator_anti_first),
    actual_peak (peak_from_root (by norm_num) (by norm_num)
    hs hzs numerator_anti_third),?_⟩
  linarith [hr.2,hs.1]

/-- The first local maximum is strictly suboptimal, has negative score slope,
and is a well-defined fixed point of Newton's method for the actual log score. -/
theorem suboptimal_newton_fixed_point : ∃ r : ℝ,
    StrictPeak likelihood (83/1000) (21/250) r ∧
    likelihood r < likelihood (17/20) ∧ score r = 0 ∧
    deriv score r < 0 ∧ newtonStep r = r := by
  obtain ⟨r,hr,hzr⟩ := first_root
  have hr01 : r ∈ Icc 0 1 := by constructor <;> linarith [hr.1,hr.2]
  have hn : numeratorSlope r < 0 := numeratorSlope_neg_first
    (by constructor <;> linarith [hr.1,hr.2])
  have hs : score r = 0 := by simp [score,hzr]
  have hd : deriv score r < 0 := by
    rw [scoreSlope_at_root hr01 hzr]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hn)
      (denominator_pos hr01)
  refine ⟨r,actual_peak (peak_from_root (by norm_num) (by norm_num)
    hr hzr numerator_anti_first),?_,hs,hd,?_⟩
  · rw [likelihood_factorization, likelihood_factorization]
    apply mul_lt_mul_of_pos_left _ scale_pos
    exact lt_of_le_of_lt (first_interval_upper ⟨hr.1.le,hr.2.le⟩) exact_height_gap
  · simp [newtonStep,hs]

/-- Repeating every observed column preserves the strict suboptimal peak.
Thus the obstruction occurs at every positive multiple of thirteen sites. -/
theorem replicated_suboptimal_peak (m : ℕ) (hm : 0 < m) : ∃ r : ℝ,
    StrictPeak (fun x => likelihood x ^ m) (83/1000) (21/250) r ∧
    likelihood r ^ m < likelihood (17/20) ^ m := by
  obtain ⟨r,hpeak,hgap,_,_,_⟩ := suboptimal_newton_fixed_point
  have hr01 : r ∈ Icc 0 1 := by constructor <;> linarith [hpeak.1.1,hpeak.1.2]
  have hrpos := likelihood_pos hr01
  refine ⟨r,⟨hpeak.1,?_⟩,?_⟩
  · intro x hx hne
    have hxpos := likelihood_pos (show x ∈ Icc 0 1 by
      constructor <;> linarith [hx.1,hx.2])
    have hlt := hpeak.2 x hx hne
    exact pow_lt_pow_left₀ hlt hxpos.le (Nat.ne_of_gt hm)
  · exact pow_lt_pow_left₀ hgap hrpos.le (Nat.ne_of_gt hm)

/-- A useful quantitative margin that amplifies under column replication. -/
theorem quantitative_height_gap :
    (1001/1000 : ℝ) * firstPeakUpper < scaledLikelihood (17/20) := by
  norm_num [firstPeakUpper, scaledLikelihood, q₁, q₂, q₃]

theorem quantitative_interval_gap {x : ℝ} (hx : x ∈ Icc (83/1000) (21/250)) :
    (1001/1000 : ℝ) * likelihood x < likelihood (17/20) := by
  rw [likelihood_factorization, likelihood_factorization]
  calc
    (1001/1000 : ℝ)*(likelihoodScale*scaledLikelihood x) =
        likelihoodScale*((1001/1000 : ℝ)*scaledLikelihood x) := by ring
    _ ≤ likelihoodScale*((1001/1000 : ℝ)*firstPeakUpper) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (first_interval_upper hx) (by norm_num)) scale_pos.le
    _ < likelihoodScale*scaledLikelihood (17/20) :=
      mul_lt_mul_of_pos_left quantitative_height_gap scale_pos

/-- Uniform quantitative amplification at every length 13m. -/
theorem replicated_quantitative_peak (m : ℕ) (hm : 0 < m) : ∃ r : ℝ,
    StrictPeak (fun x => likelihood x ^ m) (83/1000) (21/250) r ∧
    (1001/1000 : ℝ)^m * likelihood r^m < likelihood (17/20)^m := by
  obtain ⟨r,hp,_⟩ := replicated_suboptimal_peak m hm
  have hrpos := likelihood_pos (show r ∈ Icc 0 1 by
    constructor <;> linarith [hp.1.1,hp.1.2])
  have hg := quantitative_interval_gap ⟨hp.1.1.le,hp.1.2.le⟩
  have hpow := pow_lt_pow_left₀ hg (show 0 ≤ (1001/1000 : ℝ)*likelihood r by positivity)
    (Nat.ne_of_gt hm)
  exact ⟨r,hp,by simpa only [mul_pow] using hpow⟩

/-- The obstruction is also present with exactly uniform empirical base frequencies. -/
theorem balanced_suboptimal_peak : ∃ r : ℝ,
    StrictPeak balancedLikelihood (83/1000) (21/250) r ∧
    (1001/1000 : ℝ)^4 * balancedLikelihood r < balancedLikelihood (17/20) := by
  obtain ⟨r,hp,hg⟩ := replicated_quantitative_peak 4 (by norm_num)
  refine ⟨r,?_,?_⟩
  · simpa only [StrictPeak, balanced_likelihood] using hp
  · simpa only [balanced_likelihood] using hg

/-- Chain rule for the physical K2P branch-length coordinate. -/
theorem hasDerivAt_fourier (t : ℝ) : HasDerivAt fourier (-(fourier t)/2) t := by
  have h := (((hasDerivAt_id t).neg).div_const 2).exp
  convert h using 1 <;>
    first
    | rfl
    | (funext u; rfl)
    | (simp only [fourier, Pi.neg_apply, id_eq] <;> ring)

theorem fourier_mem {t : ℝ} (ht : 0 ≤ t) : fourier t ∈ Icc 0 1 := by
  unfold fourier
  constructor
  · exact (Real.exp_pos _).le
  · apply Real.exp_le_one_iff.mpr
    linarith

theorem fourier_inverse {r : ℝ} (hr : 0 < r) : fourier (-2*Real.log r) = r := by
  unfold fourier
  rw [show -(-2*Real.log r)/2 = Real.log r by ring]
  exact Real.exp_log hr

/-- The physical-coordinate score is the derivative of the actual log likelihood. -/
theorem hasDerivAt_branchLogLikelihood {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun u => Real.log (branchLikelihood u)) (branchScore t) t := by
  have h := (hasDerivAt_logLikelihood (fourier_mem ht)).comp t (hasDerivAt_fourier t)
  convert h using 1 <;>
    first
    | rfl
    | (funext u; rfl)
    | (simp only [branchScore] <;> ring)

theorem hasDerivAt_branchScore {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt branchScore
      (fourier t / 4 * score (fourier t) + fourier t^2 / 4 * scoreSlope (fourier t)) t := by
  have hf := hasDerivAt_fourier t
  have hs := (hasDerivAt_score (fourier_mem ht)).comp t hf
  have h := ((hf.div_const 2).neg).mul hs
  convert h using 1 <;>
    first
    | rfl
    | (funext u; rfl)
    | (simp only [branchScore, Pi.neg_apply, Function.comp_apply] <;> ring)

/-- The same strictly suboptimal, nondegenerate Newton trap in ordinary branch
length t, not merely in the Fourier reparameterization. -/
theorem suboptimal_branch_length_newton_fixed_point : ∃ t : ℝ,
    0 < t ∧ branchLikelihood t < branchLikelihood (-2*Real.log (17/20)) ∧
    branchScore t = 0 ∧ deriv branchScore t < 0 ∧ branchNewtonStep t = t := by
  obtain ⟨r,hp,hgap,hs,hd,_⟩ := suboptimal_newton_fixed_point
  have hr0 : 0 < r := by linarith [hp.1.1]
  have hr1 : r < 1 := by linarith [hp.1.2]
  have hr01 : r ∈ Icc 0 1 := ⟨hr0.le,hr1.le⟩
  let t := -2*Real.log r
  have ht : 0 < t := by
    dsimp [t]
    have hlog := Real.log_neg hr0 hr1
    linarith
  have htr : fourier t = r := fourier_inverse hr0
  have hc : fourier (-2*Real.log (17/20)) = (17/20 : ℝ) := fourier_inverse (by norm_num)
  have hbs : branchScore t = 0 := by simp [branchScore,htr,hs]
  have hds : scoreSlope r < 0 := by
    rwa [(hasDerivAt_score hr01).deriv] at hd
  have hbd : deriv branchScore t < 0 := by
    rw [(hasDerivAt_branchScore ht.le).deriv,htr,hs]
    simpa using mul_neg_of_pos_of_neg
      (div_pos (sq_pos_of_pos hr0) (by norm_num : (0 : ℝ) < 4)) hds
  refine ⟨t,ht,?_,hbs,hbd,?_⟩
  · simpa only [branchLikelihood,htr,hc] using hgap
  · simp [branchNewtonStep,hbs]

end ThreeTaxonNewton
