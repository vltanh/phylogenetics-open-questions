import InvariantInfo.Asymptotic

open Filter
open scoped BigOperators Topology

namespace InvariantInfo

set_option maxHeartbeats 1200000 in
/-- The full labeled JC tripod probabilities are constant on equality classes. -/
theorem rawTripod_class_formula (u v z : ℝ) (a b c : Fin 4) :
    rawTripod u v z a b c =
      jcClassPolynomial u v z (equalityClass a b c)/
        classMultiplicity (equalityClass a b c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [rawTripod, jcTransition, equalityClass, jcClassPolynomial,
      classMultiplicity, Fin.sum_univ_succ] <;> ring

/-- Lemma 2.2: the factor lost by grouping labeled observations is parameter-independent. -/
theorem labelled_likelihood_factorization (n : ℕ) (a b c : Fin n → Fin 4)
    (p : Fin 5 → ℝ) :
    (∏ i, labelledLaw p (a i) (b i) (c i)) =
      (∏ i, (classMultiplicity (equalityClass (a i) (b i) (c i)))⁻¹) *
      ∏ i, p (equalityClass (a i) (b i) (c i)) := by
  simp only [labelledLaw, div_eq_mul_inv, Finset.prod_mul_distrib]
  ring

/-- Lemma 2.2: grouping preserves every Fisher entry, not only likelihood maximizers. -/
theorem labelled_information_reduction (p u v : Fin 5 → ℝ)
    (hp : ∀ i, p i ≠ 0) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
      labelledLaw u a b c * labelledLaw v a b c / labelledLaw p a b c) =
      ∑ i : Fin 5, u i*v i/p i := by
  norm_num [labelledLaw, equalityClass, classMultiplicity, Fin.sum_univ_succ]
  field_simp [hp 0, hp 1, hp 2, hp 3, hp 4]
  <;> ring

/-- Lemma 2.2: the raw polynomial depends only on pair products and the triple product. -/
theorem jc_laplace_polynomial (u v z : ℝ) :
    jcClassPolynomial u v z = jcLaplaceLaw ![u*v,u*z,v*z,u*v*z] := by
  funext i
  fin_cases i <;> norm_num [jcClassPolynomial, jcLaplaceLaw]
  <;> ring

/-- Lemma 2.2: the gamma observational law is exactly the Laplace-substituted mixture. -/
theorem gamma_class_law_formula (w x y z t : ℝ) (i : Fin 5) :
    gammaClassLaw w x y z t i =
      (if i = 0 then 1-w else 0)+
      w*jcLaplaceLaw (fun j => 1-gammaDeficit (jcDistances x y z j) t) i := by
  fin_cases i <;>
    norm_num [gammaClassLaw, mass, spectralProb, jcMatrix, jcDistances,
      jcLaplaceLaw, Fin.sum_univ_succ]
  <;> ring <;> simp

/-- Lemma 2.2: the equality-class observational law has total mass one. -/
theorem gamma_class_law_mass (w x y z t : ℝ) :
    (∑ i, gammaClassLaw w x y z t i) = 1 := by
  norm_num [gammaClassLaw, mass, Fin.sum_univ_succ]
  <;> ring

theorem jc_leading_values : spectralLeading jcMatrix = ![3/16,3/16,3/16,3/8] := by
  funext i
  fin_cases i <;> norm_num [spectralLeading, jcMatrix, Fin.sum_univ_succ]

theorem jc_leading_positive (i : Fin 4) : 0 < spectralLeading jcMatrix i := by
  rw [jc_leading_values]
  fin_cases i <;> norm_num

theorem jc_leading_sum : (∑ i, spectralLeading jcMatrix i) = 15/16 := by
  rw [jc_leading_values]
  norm_num [Fin.sum_univ_succ]

/-- Lemma 4.1: the generic weighted-variance constant simplifies to the explicit JC formula. -/
theorem jc_constant_formula (x y z : ℝ) :
    leadingConstant (spectralLeading jcMatrix)
      (spectralIntercept jcMatrix (jcDistances x y z)) = jcConstant x y z := by
  rw [jc_leading_values]
  norm_num [leadingConstant, spectralIntercept, jcMatrix, jcDistances,
    Fin.sum_univ_succ, jcConstant, logMean]
  <;> ring

lemma jc_distances_positive (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (j : Fin 4) : 0 < jcDistances x y z j := by
  fin_cases j <;> simp [jcDistances] <;> linarith

/-- Lemma 4.1: for small positive shape the formal law has positive category probabilities. -/
theorem gamma_class_law_eventually_positive (x y z w : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) :
    ∀ᶠ t : ℝ in atTop, ∀ i, 0 < gammaClassLaw w x y z t i := by
  have hs := jc_distances_positive x y z hx hy hz
  have hq := spectral_probability_remainder jcMatrix (jcDistances x y z) hs
  have hd := spectral_derivative_remainder jcMatrix (jcDistances x y z) hs
  have hp := eventually_probability_positive
    (spectralProb jcMatrix (jcDistances x y z))
    (spectralSlope jcMatrix (jcDistances x y z))
    (spectralLeading jcMatrix) (spectralIntercept jcMatrix (jcDistances x y z))
    hq hd jc_leading_positive
  have hm := mass_zero (spectralProb jcMatrix (jcDistances x y z))
    (spectralSlope jcMatrix (jcDistances x y z))
    (spectralLeading jcMatrix) (spectralIntercept jcMatrix (jcDistances x y z)) hq hd
  have hc : Tendsto (fun t => 1-w*mass
      (spectralProb jcMatrix (jcDistances x y z) t)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hm.const_mul w)
  filter_upwards [hp, hc.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with t hpt hct i
  fin_cases i
  · simpa [gammaClassLaw] using hct
  · simpa [gammaClassLaw] using mul_pos hw (hpt 0)
  · simpa [gammaClassLaw] using mul_pos hw (hpt 1)
  · simpa [gammaClassLaw] using mul_pos hw (hpt 2)
  · simpa [gammaClassLaw] using mul_pos hw (hpt 3)

/-- Theorem 4.2: actual efficient information with unknown continuous gamma shape. -/
theorem jc_efficient_information_limit (x y z w : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) :
    Tendsto (fun t => (t^3/shape t)*efficientInfo w
      (spectralProb jcMatrix (jcDistances x y z) t)
      (spectralSlope jcMatrix (jcDistances x y z) t))
      atTop (𝓝 (jcConstant x y z/w)) := by
  have h := spectral_information_limit jcMatrix (jcDistances x y z)
    (jc_distances_positive x y z hx hy hz) jc_leading_positive
    (by rw [jc_leading_sum]; norm_num) w hw.ne'
  simpa only [jc_constant_formula] using h

/-- Theorem 4.2: the exact leading known-shape information. -/
theorem jc_known_information_limit (x y z w : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) :
    Tendsto (fun t => fisherWW w
      (spectralProb jcMatrix (jcDistances x y z) t)/(shape t*t))
      atTop (𝓝 (15/(16*w))) := by
  have h := spectral_known_limit jcMatrix (jcDistances x y z)
    (jc_distances_positive x y z hx hy hz) jc_leading_positive w hw.ne'
  rw [jc_leading_sum] at h
  convert h using 1 <;> ring

/-- Theorem 4.2: the loss of efficiency is fourth-order logarithmic. -/
theorem jc_relative_efficiency_limit (x y z w : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) :
    Tendsto (fun t => t^4 *
      efficientInfo w (spectralProb jcMatrix (jcDistances x y z) t)
        (spectralSlope jcMatrix (jcDistances x y z) t) /
      fisherWW w (spectralProb jcMatrix (jcDistances x y z) t))
      atTop (𝓝 (16*jcConstant x y z/15)) := by
  have h := (jc_efficient_information_limit x y z w hx hy hz hw).div
    (jc_known_information_limit x y z w hx hy hz hw)
    (by exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hw.ne'))
  have hend : (jcConstant x y z/w)/(15/(16*w)) = 16*jcConstant x y z/15 := by
    field_simp [hw.ne']
    <;> ring
  rw [hend] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp only [Pi.div_apply]
  by_cases hI : fisherWW w (spectralProb jcMatrix (jcDistances x y z) t) = 0
  · simp [hI]
  field_simp [ht.ne', (shape_pos t).ne', hI]
  <;> ring

lemma jc_log_gap_pos (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    0 < Real.log (x+y+z)-logMean x y z := by
  have h1 := Real.log_lt_log (by linarith : 0 < x+y) (by linarith : x+y < x+y+z)
  have h2 := Real.log_lt_log (by linarith : 0 < x+z) (by linarith : x+z < x+y+z)
  have h3 := Real.log_lt_log (by linarith : 0 < y+z) (by linarith : y+z < x+y+z)
  unfold logMean
  linarith

/-- Corollary 4.3: no positive JC tripod loses the leading information coefficient. -/
theorem jc_constant_positive (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    0 < jcConstant x y z := by
  have hp := sq_pos_of_pos (jc_log_gap_pos x y z hx hy hz)
  have h1 := sq_nonneg (Real.log (x+y)-logMean x y z)
  have h2 := sq_nonneg (Real.log (x+z)-logMean x y z)
  have h3 := sq_nonneg (Real.log (y+z)-logMean x y z)
  unfold jcConstant
  nlinarith

lemma logMean_le (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    logMean x y z ≤ Real.log (2*(x+y+z)/3) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := Finset.univ) (w := fun _ : Fin 3 => (1/3 : ℝ))
    (p := ![x+y,x+z,y+z]) (fun _ _ => by norm_num)
    (by norm_num [Fin.sum_univ_succ])
    (by intro i _; fin_cases i <;> simp [Set.mem_Ioi] <;> linarith)
  norm_num [Fin.sum_univ_succ, smul_eq_mul] at h
  convert h using 1
  · unfold logMean; ring
  · congr 1; ring

lemma jc_log_gap_bound (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    Real.log (3/2 : ℝ) ≤ Real.log (x+y+z)-logMean x y z := by
  have h := logMean_le x y z hx hy hz
  have heq : 2*(x+y+z)/3 = (x+y+z)/(3/2 : ℝ) := by ring
  rw [heq, Real.log_div (by linarith : x+y+z ≠ 0) (by norm_num)] at h
  linarith

/-- Corollary 4.3: a universal, sharp lower bound for the leading information coefficient. -/
theorem jc_constant_lower_bound (x y z : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (18/5 : ℝ)*(Real.log (3/2 : ℝ))^2 ≤ jcConstant x y z := by
  have hg := jc_log_gap_bound x y z hx hy hz
  have hl : 0 < Real.log (3/2 : ℝ) := Real.log_pos (by norm_num)
  have hp := mul_nonneg (sub_nonneg.mpr hg)
    (show 0 ≤ Real.log (x+y+z)-logMean x y z+Real.log (3/2 : ℝ) by linarith)
  have h1 := sq_nonneg (Real.log (x+y)-logMean x y z)
  have h2 := sq_nonneg (Real.log (x+z)-logMean x y z)
  have h3 := sq_nonneg (Real.log (y+z)-logMean x y z)
  unfold jcConstant
  nlinarith

theorem jc_constant_equal_edges (x : ℝ) (hx : 0 < x) :
    jcConstant x x x = (18/5 : ℝ)*(Real.log (3/2 : ℝ))^2 := by
  have h2 : Real.log (x+x) = Real.log 2+Real.log x := by
    rw [show x+x = 2*x by ring, Real.log_mul (by norm_num) hx.ne']
  have h3 : Real.log (x+x+x) = Real.log 3+Real.log x := by
    rw [show x+x+x = 3*x by ring, Real.log_mul (by norm_num) hx.ne']
  unfold jcConstant logMean
  rw [h2, h3, Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
  ring

/-- Corollary 4.3: equality in the sharp coefficient bound singles out equal pendant lengths. -/
theorem jc_constant_minimizers (x y z : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    jcConstant x y z = (18/5 : ℝ)*(Real.log (3/2 : ℝ))^2 ↔ x=y ∧ y=z := by
  constructor
  · intro heq
    have hg := jc_log_gap_bound x y z hx hy hz
    have hl : 0 < Real.log (3/2 : ℝ) := Real.log_pos (by norm_num)
    have hp := mul_nonneg (sub_nonneg.mpr hg)
      (show 0 ≤ Real.log (x+y+z)-logMean x y z+Real.log (3/2 : ℝ) by linarith)
    have h1 := sq_nonneg (Real.log (x+y)-logMean x y z)
    have h2 := sq_nonneg (Real.log (x+z)-logMean x y z)
    have h3 := sq_nonneg (Real.log (y+z)-logMean x y z)
    have hzero : (Real.log (x+y)-logMean x y z)^2+
        (Real.log (x+z)-logMean x y z)^2+
        (Real.log (y+z)-logMean x y z)^2 = 0 := by
      unfold jcConstant at heq
      nlinarith
    have he1 : Real.log (x+y) = logMean x y z := by nlinarith
    have he2 : Real.log (x+z) = logMean x y z := by nlinarith
    have he3 : Real.log (y+z) = logMean x y z := by nlinarith
    have hs12 : x+y = x+z := Real.log_injOn_pos (show 0 < x+y by linarith) (show 0 < x+z by linarith) (he1.trans he2.symm)
    have hs13 : x+y = y+z := Real.log_injOn_pos (show 0 < x+y by linarith) (show 0 < y+z by linarith) (he1.trans he3.symm)
    constructor <;> linarith
  · rintro ⟨hxy,hyz⟩
    subst y
    subst z
    exact jc_constant_equal_edges x hx

end InvariantInfo
