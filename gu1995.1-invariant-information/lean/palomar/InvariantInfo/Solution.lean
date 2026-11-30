import InvariantInfo.Main

/-! Candidate solutions to exactly the independent Challenge statements.
Source-reviewed draft only. Neither this file nor its dependencies have been compiled. -/
open Filter InvariantInfo
open scoped BigOperators Topology
namespace InvariantInfoChallenge

/-- Theorem 2.1. -/
theorem wedge_identity {ι : Type*} [Fintype ι]  (q d : ι → ℝ) (hq : ∀ i, q i ≠ 0) :
    wedge q d = mass q * slopeEnergy q d - (slopeSum d)^2 := by
  exact InvariantInfo.wedge_identity q d hq

/-- Theorem 2.1. -/
theorem wedge_nonneg {ι : Type*} [Fintype ι]  (q d : ι → ℝ) (hq : ∀ i, 0 < q i) : 0 ≤ wedge q d := by
  exact InvariantInfo.wedge_nonneg q d hq

/-- Theorem 2.1. -/
theorem fisherWW_formula {ι : Type*} [Fintype ι]  (w : ℝ) (q : ι → ℝ) (hw : w ≠ 0)
    (hq : ∀ i, q i ≠ 0) (hz : 1 - w * mass q ≠ 0) :
    fisherWW w q = mass q / (w * (1 - w * mass q)) := by
  exact InvariantInfo.fisherWW_formula w q hw hq hz

/-- Theorem 2.1. -/
theorem fisherWA_formula {ι : Type*} [Fintype ι]  (w : ℝ) (q d : ι → ℝ) (hw : w ≠ 0)
    (hq : ∀ i, q i ≠ 0) (hz : 1 - w * mass q ≠ 0) :
    fisherWA w q d = slopeSum d / (1 - w * mass q) := by
  exact InvariantInfo.fisherWA_formula w q d hw hq hz

/-- Theorem 2.1. -/
theorem fisherAA_formula {ι : Type*} [Fintype ι]  (w : ℝ) (q d : ι → ℝ) (hw : w ≠ 0)
    (hq : ∀ i, q i ≠ 0) :
    fisherAA w q d = w * slopeEnergy q d +
      w^2 * (slopeSum d)^2 / (1 - w * mass q) := by
  exact InvariantInfo.fisherAA_formula w q d hw hq

/-- Theorem 2.1. -/
theorem fisherAA_wedge {ι : Type*} [Fintype ι]  (w : ℝ) (q d : ι → ℝ) (hw : w ≠ 0)
    (hq : ∀ i, q i ≠ 0) (hz : 1 - w * mass q ≠ 0) :
    fisherAA w q d =
      w * (slopeEnergy q d - w * wedge q d) / (1 - w * mass q) := by
  exact InvariantInfo.fisherAA_wedge w q d hw hq hz

/-- Theorem 2.1. -/
theorem efficientInfo_formula {ι : Type*} [Fintype ι]  (w : ℝ) (q d : ι → ℝ) (hw : w ≠ 0)
    (hq : ∀ i, q i ≠ 0) (hz : 1 - w * mass q ≠ 0)
    (hden : slopeEnergy q d - w * wedge q d ≠ 0) :
    efficientInfo w q d = closedInfo w q d := by
  exact InvariantInfo.efficientInfo_formula w q d hw hq hz hden

/-- Theorem 2.1. -/
theorem fisher_determinant {ι : Type*} [Fintype ι]  (w : ℝ) (q d : ι → ℝ) (hw : w ≠ 0)
    (hq : ∀ i, q i ≠ 0) (hz : 1 - w * mass q ≠ 0) :
    fisherWW w q * fisherAA w q d - (fisherWA w q d)^2 =
      wedge q d / (1 - w * mass q) := by
  exact InvariantInfo.fisher_determinant w q d hw hq hz

/-- Theorem 2.1. -/
theorem profiled_denominator_pos {ι : Type*} [Fintype ι]  (w : ℝ) (q d : ι → ℝ)
    (hw : 0 < w) (hq : ∀ i, 0 < q i) (hz : 0 < 1-w*mass q)
    (hA : 0 < slopeEnergy q d) :
    0 < slopeEnergy q d - w * wedge q d := by
  exact InvariantInfo.profiled_denominator_pos w q d hw hq hz hA

/-- Lemma 2.2. -/
theorem rawTripod_class_formula (u v z : ℝ) (a b c : Fin 4) :
    rawTripod u v z a b c =
      jcClassPolynomial u v z (equalityClass a b c)/
        classMultiplicity (equalityClass a b c) := by
  exact InvariantInfo.rawTripod_class_formula u v z a b c

/-- Lemma 2.2. -/
theorem jc_laplace_polynomial (u v z : ℝ) :
    jcClassPolynomial u v z = jcLaplaceLaw ![u*v,u*z,v*z,u*v*z] := by
  exact InvariantInfo.jc_laplace_polynomial u v z

/-- Lemma 2.2. -/
theorem gamma_class_law_formula (w x y z t : ℝ) (i : Fin 5) :
    gammaClassLaw w x y z t i =
      (if i = 0 then 1-w else 0)+
      w*jcLaplaceLaw (fun j => 1-gammaDeficit (jcDistances x y z j) t) i := by
  exact InvariantInfo.gamma_class_law_formula w x y z t i

/-- Lemma 2.2. -/
theorem gamma_class_law_mass (w x y z t : ℝ) :
    (∑ i, gammaClassLaw w x y z t i) = 1 := by
  exact InvariantInfo.gamma_class_law_mass w x y z t

/-- Lemma 2.2. -/
theorem labelled_likelihood_factorization (n : ℕ) (a b c : Fin n → Fin 4)
    (p : Fin 5 → ℝ) :
    (∏ i, labelledLaw p (a i) (b i) (c i)) =
      (∏ i, (classMultiplicity (equalityClass (a i) (b i) (c i)))⁻¹) *
      ∏ i, p (equalityClass (a i) (b i) (c i)) := by
  exact InvariantInfo.labelled_likelihood_factorization n a b c p

/-- Lemma 2.2. -/
theorem labelled_information_reduction (p u v : Fin 5 → ℝ)
    (hp : ∀ i, p i ≠ 0) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
      labelledLaw u a b c * labelledLaw v a b c / labelledLaw p a b c) =
      ∑ i : Fin 5, u i*v i/p i := by
  exact InvariantInfo.labelled_information_reduction p u v hp

/-- Lemma 3.1. -/
theorem deficit_hasDerivAt (s alpha : ℝ) (hs : 0 < s) (ha : 0 < alpha) :
    HasDerivAt (deficit s)
      (Real.exp (-alpha*Real.log (1+s/alpha)) *
        (Real.log (1+s/alpha)-s/(s+alpha))) alpha := by
  exact InvariantInfo.deficit_hasDerivAt s alpha hs ha

/-- Lemma 3.1. -/
theorem slope_hasDerivAt (s t : ℝ) (hs : 0 < s) :
    HasDerivAt (deficit s) (slope s t) (shape t) := by
  exact InvariantInfo.slope_hasDerivAt s t hs

/-- Lemma 3.1. -/
theorem gamma_probability_remainder (s : ℝ) (hs : 0 < s) :
    Tendsto (fun t => t*(gammaDeficit s t/shape t-t-Real.log s)) atTop (𝓝 0) := by
  exact InvariantInfo.gamma_probability_remainder s hs

/-- Lemma 3.1. -/
theorem gamma_derivative_remainder (s : ℝ) (hs : 0 < s) :
    Tendsto (fun t => t*(slope s t-t-Real.log s+1)) atTop (𝓝 0) := by
  exact InvariantInfo.gamma_derivative_remainder s hs

/-- Lemma 3.2. -/
theorem cross_limit {ι : Type*} [Fintype ι]
    (q d : ℝ → ι → ℝ) (a b : ι → ℝ)
    (hq : ∀ i, Tendsto (fun t => t*(q t i/shape t-a i*t-b i)) atTop (𝓝 0))
    (hd : ∀ i, Tendsto (fun t => t*(d t i-a i*t-b i+a i)) atTop (𝓝 0))  (i j : ι) :
    Tendsto (fun t => (q t i*d t j-q t j*d t i)/shape t)
      atTop (𝓝 (a i*b j-a j*b i)) := by
  exact InvariantInfo.cross_limit q d a b hq hd i j

/-- Lemma 3.2. -/
theorem scaled_wedge_limit {ι : Type*} [Fintype ι]
    (q d : ℝ → ι → ℝ) (a b : ι → ℝ)
    (hq : ∀ i, Tendsto (fun t => t*(q t i/shape t-a i*t-b i)) atTop (𝓝 0))
    (hd : ∀ i, Tendsto (fun t => t*(d t i-a i*t-b i+a i)) atTop (𝓝 0))  (ha : ∀ i, a i ≠ 0) :
    Tendsto (fun t => t^2*wedge (q t) (d t)) atTop (𝓝 (wedge a b)) := by
  exact InvariantInfo.scaled_wedge_limit q d a b hq hd ha

/-- Lemma 3.2. -/
theorem scaled_energy_limit {ι : Type*} [Fintype ι]
    (q d : ℝ → ι → ℝ) (a b : ι → ℝ)
    (hq : ∀ i, Tendsto (fun t => t*(q t i/shape t-a i*t-b i)) atTop (𝓝 0))
    (hd : ∀ i, Tendsto (fun t => t*(d t i-a i*t-b i+a i)) atTop (𝓝 0))  (ha : ∀ i, a i ≠ 0) :
    Tendsto (fun t => (shape t/t)*slopeEnergy (q t) (d t))
      atTop (𝓝 (∑ i, a i)) := by
  exact InvariantInfo.scaled_energy_limit q d a b hq hd ha

/-- Lemma 3.2. -/
theorem profiled_denominator_limit {ι : Type*} [Fintype ι]
    (q d : ℝ → ι → ℝ) (a b : ι → ℝ)
    (hq : ∀ i, Tendsto (fun t => t*(q t i/shape t-a i*t-b i)) atTop (𝓝 0))
    (hd : ∀ i, Tendsto (fun t => t*(d t i-a i*t-b i+a i)) atTop (𝓝 0))  (w : ℝ) (ha : ∀ i, a i ≠ 0) :
    Tendsto (fun t => (shape t/t)*
      (slopeEnergy (q t) (d t)-w*wedge (q t) (d t)))
      atTop (𝓝 (∑ i, a i)) := by
  exact InvariantInfo.profiled_denominator_limit q d a b hq hd w ha

/-- Lemma 3.2. -/
theorem mass_scaled_limit {ι : Type*} [Fintype ι]
    (q d : ℝ → ι → ℝ) (a b : ι → ℝ)
    (hq : ∀ i, Tendsto (fun t => t*(q t i/shape t-a i*t-b i)) atTop (𝓝 0))
    (hd : ∀ i, Tendsto (fun t => t*(d t i-a i*t-b i+a i)) atTop (𝓝 0))  :
    Tendsto (fun t => mass (q t)/(shape t*t)) atTop (𝓝 (∑ i, a i)) := by
  exact InvariantInfo.mass_scaled_limit q d a b hq hd

/-- Lemma 3.2. -/
theorem mass_zero {ι : Type*} [Fintype ι]
    (q d : ℝ → ι → ℝ) (a b : ι → ℝ)
    (hq : ∀ i, Tendsto (fun t => t*(q t i/shape t-a i*t-b i)) atTop (𝓝 0))
    (hd : ∀ i, Tendsto (fun t => t*(d t i-a i*t-b i+a i)) atTop (𝓝 0))  : Tendsto (fun t => mass (q t)) atTop (𝓝 0) := by
  exact InvariantInfo.mass_zero q d a b hq hd

/-- Theorem 3.3. -/
theorem efficient_information_limit {ι : Type*} [Fintype ι]
    (q d : ℝ → ι → ℝ) (a b : ι → ℝ)
    (hq : ∀ i, Tendsto (fun t => t*(q t i/shape t-a i*t-b i)) atTop (𝓝 0))
    (hd : ∀ i, Tendsto (fun t => t*(d t i-a i*t-b i+a i)) atTop (𝓝 0))  (w : ℝ) (hw : w ≠ 0) (ha : ∀ i, 0 < a i)
    (hK : (∑ i, a i) ≠ 0) :
    Tendsto (fun t => (t^3/shape t)*efficientInfo w (q t) (d t))
      atTop (𝓝 (leadingConstant a b/w)) := by
  exact InvariantInfo.efficient_information_limit q d a b hq hd w hw ha hK

/-- Theorem 3.3. -/
theorem known_information_limit {ι : Type*} [Fintype ι]
    (q d : ℝ → ι → ℝ) (a b : ι → ℝ)
    (hq : ∀ i, Tendsto (fun t => t*(q t i/shape t-a i*t-b i)) atTop (𝓝 0))
    (hd : ∀ i, Tendsto (fun t => t*(d t i-a i*t-b i+a i)) atTop (𝓝 0))  (w : ℝ) (hw : w ≠ 0) (ha : ∀ i, 0 < a i) :
    Tendsto (fun t => fisherWW w (q t)/(shape t*t))
      atTop (𝓝 ((∑ i, a i)/w)) := by
  exact InvariantInfo.known_information_limit q d a b hq hd w hw ha

/-- Theorem 3.3. -/
theorem eventually_probability_positive {ι : Type*} [Fintype ι]
    (q d : ℝ → ι → ℝ) (a b : ι → ℝ)
    (hq : ∀ i, Tendsto (fun t => t*(q t i/shape t-a i*t-b i)) atTop (𝓝 0))
    (hd : ∀ i, Tendsto (fun t => t*(d t i-a i*t-b i+a i)) atTop (𝓝 0))  (ha : ∀ i, 0 < a i) :
    ∀ᶠ t : ℝ in atTop, ∀ i, 0 < q t i := by
  exact InvariantInfo.eventually_probability_positive q d a b hq hd ha

/-- Theorem 3.3. -/
theorem spectral_information_limit {ι κ : Type*} [Fintype ι] [Fintype κ]  (M : ι → κ → ℝ) (s : κ → ℝ)
    (hs : ∀ j, 0 < s j) (ha : ∀ i, 0 < spectralLeading M i)
    (hK : (∑ i, spectralLeading M i) ≠ 0) (w : ℝ) (hw : w ≠ 0) :
    Tendsto (fun t => (t^3/shape t)*efficientInfo w
      (spectralProb M s t) (spectralSlope M s t))
      atTop (𝓝 (leadingConstant (spectralLeading M) (spectralIntercept M s)/w)) := by
  exact InvariantInfo.spectral_information_limit M s hs ha hK w hw

/-- Theorem 3.3. -/
theorem spectral_known_limit {ι κ : Type*} [Fintype ι] [Fintype κ]  (M : ι → κ → ℝ) (s : κ → ℝ)
    (hs : ∀ j, 0 < s j) (ha : ∀ i, 0 < spectralLeading M i)
    (w : ℝ) (hw : w ≠ 0) :
    Tendsto (fun t => fisherWW w (spectralProb M s t)/(shape t*t))
      atTop (𝓝 ((∑ i, spectralLeading M i)/w)) := by
  exact InvariantInfo.spectral_known_limit M s hs ha w hw

/-- Theorem 3.3. -/
theorem spectral_hasDerivAt {ι κ : Type*} [Fintype ι] [Fintype κ] (M : ι → κ → ℝ) (s : κ → ℝ) (hs : ∀ j, 0 < s j)  (i : ι) (t : ℝ) :
    HasDerivAt (fun alpha => ∑ j, M i j * deficit (s j) alpha)
      (spectralSlope M s t i) (shape t) := by
  exact InvariantInfo.spectral_hasDerivAt M s hs i t

/-- Lemma 4.1. -/
theorem jc_leading_values : spectralLeading jcMatrix = ![3/16,3/16,3/16,3/8] := by
  exact InvariantInfo.jc_leading_values

/-- Lemma 4.1. -/
theorem jc_leading_sum : (∑ i, spectralLeading jcMatrix i) = 15/16 := by
  exact InvariantInfo.jc_leading_sum

/-- Lemma 4.1. -/
theorem jc_constant_formula (x y z : ℝ) :
    leadingConstant (spectralLeading jcMatrix)
      (spectralIntercept jcMatrix (jcDistances x y z)) = jcConstant x y z := by
  exact InvariantInfo.jc_constant_formula x y z

/-- Lemma 4.1. -/
theorem gamma_class_law_eventually_positive (x y z w : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) :
    ∀ᶠ t : ℝ in atTop, ∀ i, 0 < gammaClassLaw w x y z t i := by
  exact InvariantInfo.gamma_class_law_eventually_positive x y z w hx hy hz hw

/-- Theorem 4.2. -/
theorem jc_efficient_information_limit (x y z w : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) :
    Tendsto (fun t => (t^3/shape t)*efficientInfo w
      (spectralProb jcMatrix (jcDistances x y z) t)
      (spectralSlope jcMatrix (jcDistances x y z) t))
      atTop (𝓝 (jcConstant x y z/w)) := by
  exact InvariantInfo.jc_efficient_information_limit x y z w hx hy hz hw

/-- Theorem 4.2. -/
theorem jc_known_information_limit (x y z w : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) :
    Tendsto (fun t => fisherWW w
      (spectralProb jcMatrix (jcDistances x y z) t)/(shape t*t))
      atTop (𝓝 (15/(16*w))) := by
  exact InvariantInfo.jc_known_information_limit x y z w hx hy hz hw

/-- Theorem 4.2. -/
theorem jc_relative_efficiency_limit (x y z w : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) :
    Tendsto (fun t => t^4 *
      efficientInfo w (spectralProb jcMatrix (jcDistances x y z) t)
        (spectralSlope jcMatrix (jcDistances x y z) t) /
      fisherWW w (spectralProb jcMatrix (jcDistances x y z) t))
      atTop (𝓝 (16*jcConstant x y z/15)) := by
  exact InvariantInfo.jc_relative_efficiency_limit x y z w hx hy hz hw

/-- Corollary 4.3. -/
theorem jc_constant_positive (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    0 < jcConstant x y z := by
  exact InvariantInfo.jc_constant_positive x y z hx hy hz

/-- Corollary 4.3. -/
theorem jc_constant_lower_bound (x y z : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (18/5 : ℝ)*(Real.log (3/2 : ℝ))^2 ≤ jcConstant x y z := by
  exact InvariantInfo.jc_constant_lower_bound x y z hx hy hz

/-- Corollary 4.3. -/
theorem jc_constant_minimizers (x y z : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    jcConstant x y z = (18/5 : ℝ)*(Real.log (3/2 : ℝ))^2 ↔ x=y ∧ y=z := by
  exact InvariantInfo.jc_constant_minimizers x y z hx hy hz

end InvariantInfoChallenge
