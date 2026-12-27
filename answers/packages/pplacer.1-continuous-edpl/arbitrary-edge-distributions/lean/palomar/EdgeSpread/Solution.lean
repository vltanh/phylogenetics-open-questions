import EdgeSpread.Representatives

namespace EdgeSpreadChallenge

open EdgeSpread
open scoped BigOperators
open MeasureTheory
variable {E : Type*} [Fintype E] [DecidableEq E]

theorem chord_bound (L x y : ℝ) (hx : x ∈ Set.Icc 0 L)
    (hy : y ∈ Set.Icc 0 L) :
    L*|x-y| ≤ L*(x+y)-2*x*y := by
  exact EdgeSpread.chord_bound L x y hx hy

theorem mean_mem_interval (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (L : ℝ) (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc 0 L) :
    mean μ ∈ Set.Icc 0 L := by
  exact EdgeSpread.mean_mem_interval μ L hμ

theorem gini_nonnegative (μ : Measure ℝ) : 0 ≤ gini μ := by
  exact EdgeSpread.gini_nonnegative μ

theorem gini_upper (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (L : ℝ) (hL : 0 < L) (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc 0 L) :
    gini μ ≤ 2*mean μ*(L-mean μ)/L := by
  exact EdgeSpread.gini_upper μ L hL hμ

theorem endpointLaw_probability (L q : ℝ) (hq : q ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (endpointLaw L q) := by
  exact EdgeSpread.endpointLaw_probability L q hq

theorem endpointLaw_support (L q : ℝ) (hL : 0 ≤ L) :
    ∀ᵐ x ∂endpointLaw L q, x ∈ Set.Icc 0 L := by
  exact EdgeSpread.endpointLaw_support L q hL

theorem endpoint_exact (L q : ℝ) (hL : 0 ≤ L) (hq : q ∈ Set.Icc 0 1) :
    mean (endpointLaw L q) = q*L ∧
    gini (endpointLaw L q) = 2*q*(1-q)*L := by
  exact EdgeSpread.endpoint_exact L q hL hq

theorem dirac_exact (m : ℝ) :
    mean (Measure.dirac m) = m ∧ gini (Measure.dirac m) = 0 := by
  exact EdgeSpread.dirac_exact m

theorem upper_attainment (L m : ℝ) (hL : 0 < L) (hm : m ∈ Set.Icc 0 L) :
    IsProbabilityMeasure (endpointLaw L (m/L)) ∧
    (∀ᵐ x ∂endpointLaw L (m/L), x ∈ Set.Icc 0 L) ∧
    mean (endpointLaw L (m/L)) = m ∧
    gini (endpointLaw L (m/L)) = 2*m*(L-m)/L := by
  exact EdgeSpread.upper_attainment L m hL hm

theorem spread_decomposition (c a : E → E → ℝ) (μ : E → Measure ℝ)
    [∀ e, IsProbabilityMeasure (μ e)] (p : E → ℝ)
    (hμ : ∀ e, Integrable (fun x : ℝ => x) (μ e)) :
    spreadDistance c a μ p = meanDistance c a μ p + ∑ e, (p e)^2*gini (μ e) := by
  exact EdgeSpread.spread_decomposition c a μ p hμ

theorem spread_bounds (c a : E → E → ℝ) (μ : E → Measure ℝ)
    [∀ e, IsProbabilityMeasure (μ e)] (p L : E → ℝ)
    (hL : ∀ e, 0 < L e)
    (hs : ∀ e, ∀ᵐ x ∂μ e, x ∈ Set.Icc 0 (L e)) :
    0 ≤ spreadDistance c a μ p-meanDistance c a μ p ∧
    spreadDistance c a μ p-meanDistance c a μ p ≤ upperCorrection L μ p := by
  exact EdgeSpread.spread_bounds c a μ p L hL hs

theorem mean_replacement_attains (c a : E → E → ℝ) (μ : E → Measure ℝ) (p : E → ℝ) :
    spreadDistance c a (fun e => Measure.dirac (mean (μ e))) p = meanDistance c a μ p := by
  exact EdgeSpread.mean_replacement_attains c a μ p

theorem endpoint_replacement_attains (c a : E → E → ℝ) (μ : E → Measure ℝ)
    [∀ e, IsProbabilityMeasure (μ e)] (p L : E → ℝ)
    (hL : ∀ e, 0 < L e)
    (hs : ∀ e, ∀ᵐ x ∂μ e, x ∈ Set.Icc 0 (L e)) :
    spreadDistance c a (fun e => endpointLaw (L e) (mean (μ e)/L e)) p =
      meanDistance c a μ p+upperCorrection L μ p := by
  exact EdgeSpread.endpoint_replacement_attains c a μ p L hL hs

theorem spread_mesh_bound (c a : E → E → ℝ) (μ : E → Measure ℝ)
    [∀ e, IsProbabilityMeasure (μ e)] (p L : E → ℝ) (h : ℝ)
    (hp : ∀ e, 0 ≤ p e) (hpsum : ∑ e, p e = 1)
    (hL : ∀ e, 0 < L e ∧ L e ≤ h)
    (hs : ∀ e, ∀ᵐ x ∂μ e, x ∈ Set.Icc 0 (L e)) :
    spreadDistance c a μ p-meanDistance c a μ p ≤ h/2 := by
  exact EdgeSpread.spread_mesh_bound c a μ p L h hp hpsum hL hs

theorem representative_error (c a : E → E → ℝ) (μ : E → Measure ℝ)
    (p r : E → ℝ) (hp : ∀ e, 0 ≤ p e) (hpsum : ∑ e, p e = 1)
    (ha : ∀ e f, e ≠ f → |a e f| ≤ 1) :
    |meanDistance c a μ p-representativeDistance c a p r| ≤
      2*∑ e, p e*|mean (μ e)-r e| := by
  exact EdgeSpread.representative_error c a μ p r hp hpsum ha

end EdgeSpreadChallenge
