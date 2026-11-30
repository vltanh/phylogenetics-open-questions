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

end RateThresholdChallenge
