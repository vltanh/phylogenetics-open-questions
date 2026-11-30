import RateThreshold.Main

set_option autoImplicit false
open Filter
open scoped Topology
open RateThreshold

namespace RateThresholdChallenge

theorem raw_true_formula (x y : ℝ) : rawTrue x y = trueWeight x y := by
  exact RateThreshold.raw_true_formula x y

theorem raw_false_formula (x y : ℝ) : rawFalse x y = falseWeight x y := by
  exact RateThreshold.raw_false_formula x y

theorem raw_other_false_formula (x y : ℝ) : rawFalseOther x y = falseWeight x y := by
  exact RateThreshold.raw_other_false_formula x y

theorem actual_pendant_formula (i : Fin 4) {x y : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : y ≤ 1) :
    actualPendant i x y = pendantWeight x y := by
  exact RateThreshold.actual_pendant_formula i hx hx' hy

theorem actual_mean_pendant_formula {x y : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : y ≤ 1) :
    actualMeanPendant x y = pendantWeight x y := by
  exact RateThreshold.actual_mean_pendant_formula hx hx' hy

theorem quartet_gap (x y : ℝ) :
    trueWeight x y - falseWeight x y = 3*x^2*(1+x^2)*(1-y)/8 := by
  exact RateThreshold.quartet_gap x y

theorem pendant_positive {x y : ℝ} (hx : 0 < x) (hx' : x < 1) (hy : 0 ≤ y) :
    0 < pendantWeight x y := by
  exact RateThreshold.pendant_positive hx hx' hy

theorem exact_threshold_interval {p f d θ : ℝ} (hd : 0 < d) :
    Correct p f d θ ↔ f/d < θ ∧ θ ≤ p/d := by
  exact RateThreshold.exact_threshold_interval hd

theorem separation {z y : ℝ} (hz : 0 < z) (hz' : z < 1)
    (hy : 0 ≤ y) (hy' : y ≤ z) :
    falseWeight (z^3) y < pendantWeight (z^3) y / 3 ∧
      pendantWeight (z^3) y / 3 < trueWeight (z^3) y := by
  exact RateThreshold.separation hz hz' hy hy'

theorem rate_uniform_iff {t s θ : ℝ} (ht : 0 < t) (hs : 0 < s) :
    RateUniform t s θ ↔ θ = 1/3 ∧ t/3 ≤ s := by
  exact RateThreshold.rate_uniform_iff ht hs

theorem no_other_percentage {t s c : ℝ} (ht : 0 < t) (hs : 0 < s) :
    RateUniform t s (c/100) ↔ c = 100/3 ∧ t/3 ≤ s := by
  exact RateThreshold.no_other_percentage ht hs

theorem saturation_limits {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    Tendsto (fun r : ℝ => trueWeight (fidelity r t) (fidelity r s)) atTop (𝓝 (3/64)) ∧
    Tendsto (fun r : ℝ => falseWeight (fidelity r t) (fidelity r s)) atTop (𝓝 (3/64)) ∧
    Tendsto (fun r : ℝ => pendantWeight (fidelity r t) (fidelity r s)) atTop (𝓝 (9/64)) := by
  exact RateThreshold.saturation_limits ht hs

theorem true_derivative (t s : ℝ) :
    HasDerivAt (fun r => trueWeight (fidelity r t) (fidelity r s)) (3*s/4) 0 := by
  exact RateThreshold.true_derivative t s

theorem pendant_derivative (t s : ℝ) :
    HasDerivAt (fun r => pendantWeight (fidelity r t) (fidelity r s)) (3*t/4) 0 := by
  exact RateThreshold.pendant_derivative t s

theorem finite_mixture_separation {ι : Type*} (I : Finset ι) (w z y : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i)
    (hz : ∀ i ∈ I, 0 < z i ∧ z i < 1)
    (hy : ∀ i ∈ I, 0 ≤ y i ∧ y i ≤ z i)
    (hpos : ∃ i ∈ I, 0 < w i) :
    (∑ i ∈ I, w i * falseWeight ((z i)^3) (y i)) <
        (∑ i ∈ I, w i * pendantWeight ((z i)^3) (y i))/3 ∧
      (∑ i ∈ I, w i * pendantWeight ((z i)^3) (y i))/3 <
        ∑ i ∈ I, w i * trueWeight ((z i)^3) (y i) := by
  exact RateThreshold.finite_mixture_separation I w z y hw hz hy hpos

theorem finite_mixture_pendant {ι : Type*} (I : Finset ι) (w x y : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i)
    (hx : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1)
    (hy : ∀ i ∈ I, y i ≤ 1) :
    min (∑ i ∈ I, w i * (tripletSame (x i) (y i) - rawTrue (x i) (y i)))
      (∑ i ∈ I, w i * (tripletCross (x i) (y i) - rawFalse (x i) (y i))) =
      ∑ i ∈ I, w i * pendantWeight (x i) (y i) := by
  exact RateThreshold.finite_mixture_pendant I w x y hw hx hy

theorem robust_threshold {p f d phat fhat dhat ε δ : ℝ}
    (hp : |phat-p| ≤ ε) (hf : |fhat-f| ≤ ε) (hd : |dhat-d| ≤ 2*ε)
    (hgapF : δ ≤ d/3-f) (hgapP : δ ≤ p-d/3) (hε : 5*ε/3 < δ) :
    fhat < dhat/3 ∧ dhat/3 < phat := by
  exact RateThreshold.robust_threshold hp hf hd hgapF hgapP hε

theorem unequal_pendant_obstruction :
    let p := ∑ a : Base, ∑ b : Base, if a = b then 0 else
      joint (1/10) (9/10) (1/10) (9/10) (1/2) a a b b
    let f := ∑ a : Base, ∑ b : Base, if a = b then 0 else
      joint (1/10) (9/10) (1/10) (9/10) (1/2) a b a b
    p = 27501/640000 ∧ f = 54129/640000 ∧ ∀ d θ : ℝ, ¬Correct p f d θ := by
  exact RateThreshold.unequal_pendant_obstruction

theorem unequal_geometry_certificate :
    ((1/2 : ℝ)^12 < (1/10)*(9/10)*(1/10)*(9/10)) := by
  exact RateThreshold.unequal_geometry_certificate

theorem unequal_length_certificate :
    (-Real.log (1/10) - Real.log (9/10) - Real.log (1/10) - Real.log (9/10))/12 <
      -Real.log (1/2) := by
  exact RateThreshold.unequal_length_certificate

theorem balanced_true_formula (x z y : ℝ) :
    (∑ a : Base, ∑ b : Base, if a = b then 0 else joint x x z z y a a b b) =
      balancedTrue x z y := by
  exact RateThreshold.balanced_true_formula x z y

theorem balanced_false_formulas (x z y : ℝ) :
    (∑ a : Base, ∑ b : Base, if a = b then 0 else joint x x z z y a b a b) =
      balancedFalse x z y ∧
    (∑ a : Base, ∑ b : Base, if a = b then 0 else joint x x z z y a b b a) =
      balancedFalse x z y := by
  exact RateThreshold.balanced_false_formulas x z y

theorem balanced_actual_pendant_formula (i : Fin 4) (x z y : ℝ) :
    balancedActualPendant i x z y =
      ![balancedPendant x z y, balancedPendant x z y,
        balancedPendant z x y, balancedPendant z x y] i := by
  exact RateThreshold.balanced_actual_pendant_formula i x z y

theorem balanced_actual_mean_formula (x z y : ℝ) :
    balancedActualMean x z y = balancedMean x z y := by
  exact RateThreshold.balanced_actual_mean_formula x z y

theorem balanced_cross_mean_formula (x z y : ℝ) :
    balancedCrossMean x z y =
      3*(3-x^2-z^2-x^2*z^2+4*x*z*y*(1-x*z))/64 := by
  exact RateThreshold.balanced_cross_mean_formula x z y

theorem balanced_separation {u v y : ℝ}
    (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hv' : v < 1)
    (hy : 0 ≤ y) (hy' : y ≤ u*v) :
    balancedFalse (u^6) (v^6) y < balancedMean (u^6) (v^6) y / 3 ∧
      balancedMean (u^6) (v^6) y / 3 < balancedTrue (u^6) (v^6) y := by
  exact RateThreshold.balanced_separation hu hu' hv hv' hy hy'

theorem balanced_rate_strict {a b s r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hs : (a+b)/6 ≤ s) :
    balancedFalse (fidelity r a) (fidelity r b) (fidelity r s) <
        balancedMean (fidelity r a) (fidelity r b) (fidelity r s)/3 ∧
      balancedMean (fidelity r a) (fidelity r b) (fidelity r s)/3 <
        balancedTrue (fidelity r a) (fidelity r b) (fidelity r s) := by
  exact RateThreshold.balanced_rate_strict ha hb hr hs

theorem balanced_rate_uniform_iff {a b s θ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    BalancedRateUniform a b s θ ↔ θ = 1/3 ∧ (a+b)/6 ≤ s := by
  exact RateThreshold.balanced_rate_uniform_iff ha hb hs

theorem balanced_percentage_iff {a b s c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    BalancedRateUniform a b s (c/100) ↔ c = 100/3 ∧ (a+b)/6 ≤ s := by
  exact RateThreshold.balanced_percentage_iff ha hb hs

theorem balanced_saturation_limits {a b s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    Tendsto (fun r : ℝ => balancedTrue (fidelity r a) (fidelity r b) (fidelity r s))
      atTop (𝓝 (3/64)) ∧
    Tendsto (fun r : ℝ => balancedFalse (fidelity r a) (fidelity r b) (fidelity r s))
      atTop (𝓝 (3/64)) ∧
    Tendsto (fun r : ℝ => balancedMean (fidelity r a) (fidelity r b) (fidelity r s))
      atTop (𝓝 (9/64)) := by
  exact RateThreshold.balanced_saturation_limits ha hb hs

theorem balanced_true_derivative (a b s : ℝ) :
    HasDerivAt (fun r => balancedTrue (fidelity r a) (fidelity r b) (fidelity r s))
      (3*s/4) 0 := by
  exact RateThreshold.balanced_true_derivative a b s

theorem balanced_cross_derivative (a b s : ℝ) :
    HasDerivAt (fun r => balancedCross (fidelity r a) (fidelity r b) (fidelity r s))
      (3*a/4) 0 := by
  exact RateThreshold.balanced_cross_derivative a b s

theorem balanced_same_derivative (a b s : ℝ) :
    HasDerivAt (fun r => balancedSame (fidelity r a) (fidelity r b) (fidelity r s))
      (3*a/4) 0 := by
  exact RateThreshold.balanced_same_derivative a b s

theorem balanced_mean_right_slope (a b s : ℝ) :
    Tendsto (fun r : ℝ => r⁻¹ * balancedMean
      (fidelity r a) (fidelity r b) (fidelity r s))
      (𝓝[>] 0) (𝓝 (3*(a+b)/8)) := by
  exact RateThreshold.balanced_mean_right_slope a b s

theorem balanced_mixture_bounds {ι : Type*} (I : Finset ι) (w x z y : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) :
    (∑ i ∈ I, w i * balancedMean (x i) (z i) (y i)) ≤
      balancedMixtureMean I w x z y ∧
    balancedMixtureMean I w x z y ≤
      ∑ i ∈ I, w i * balancedCrossMean (x i) (z i) (y i) := by
  exact RateThreshold.balanced_mixture_bounds I w x z y hw

theorem balanced_finite_mixture_separation {ι : Type*}
    (I : Finset ι) (w u v y : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i)
    (hu : ∀ i ∈ I, 0 < u i ∧ u i < 1)
    (hv : ∀ i ∈ I, 0 < v i ∧ v i < 1)
    (hy : ∀ i ∈ I, 0 ≤ y i ∧ y i ≤ u i * v i)
    (hpos : ∃ i ∈ I, 0 < w i) :
    (∑ i ∈ I, w i * balancedFalse ((u i)^6) ((v i)^6) (y i)) <
      balancedMixtureMean I w (fun i => (u i)^6) (fun i => (v i)^6) y / 3 ∧
    balancedMixtureMean I w (fun i => (u i)^6) (fun i => (v i)^6) y / 3 <
      ∑ i ∈ I, w i * balancedTrue ((u i)^6) ((v i)^6) (y i) := by
  exact RateThreshold.balanced_finite_mixture_separation I w u v y hw hu hv hy hpos

end RateThresholdChallenge
