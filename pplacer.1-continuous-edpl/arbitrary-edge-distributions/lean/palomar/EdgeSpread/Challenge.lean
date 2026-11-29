import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic

open scoped BigOperators
open MeasureTheory

-- BEGIN SHARED DEFINITIONS
namespace EdgeSpread

/-- The ordinary first moment of a real probability law. -/
noncomputable def mean (μ : Measure ℝ) : ℝ := ∫ x, x ∂μ

/-- The Gini mean difference, as a literal product-measure integral. -/
noncomputable def gini (μ : Measure ℝ) : ℝ :=
  ∫ z : ℝ × ℝ, |z.1 - z.2| ∂μ.prod μ

/-- Probability `q` at the distal endpoint, `1-q` at the proximal endpoint. -/
noncomputable def endpointLaw (L q : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1-q) • Measure.dirac 0 + ENNReal.ofReal q • Measure.dirac L

/-- Two different oriented tree edges have an affine cross-distance.  On the
same edge the distance is the absolute coordinate difference.  The formal
model takes these coefficients as input; no graph parser is assumed verified. -/
noncomputable def edgeDistance {E : Type*} [DecidableEq E]
    (c a : E → E → ℝ) (e f : E) (x y : ℝ) : ℝ :=
  if e = f then |x-y| else c e f + a e f*x + a f e*y

/-- Full expected distance for a finite mixture of arbitrary edge laws. -/
noncomputable def spreadDistance {E : Type*} [Fintype E] [DecidableEq E]
    (c a : E → E → ℝ) (μ : E → Measure ℝ) (p : E → ℝ) : ℝ :=
  ∑ e, ∑ f, p e*p f *
    ∫ z : ℝ × ℝ, edgeDistance c a e f z.1 z.2 ∂(μ e).prod (μ f)

/-- Replace each edge law by its coordinate mean, keeping its mixture weight. -/
noncomputable def meanDistance {E : Type*} [Fintype E] [DecidableEq E]
    (c a : E → E → ℝ) (μ : E → Measure ℝ) (p : E → ℝ) : ℝ :=
  ∑ e, ∑ f, p e*p f * edgeDistance c a e f (mean (μ e)) (mean (μ f))

/-- A representative may be a likelihood mode rather than the conditional mean. -/
noncomputable def representativeDistance {E : Type*} [Fintype E] [DecidableEq E]
    (c a : E → E → ℝ) (p r : E → ℝ) : ℝ :=
  ∑ e, ∑ f, p e*p f * edgeDistance c a e f (r e) (r f)

/-- The sharp upper correction allowed by edge lengths and conditional means. -/
noncomputable def upperCorrection {E : Type*} [Fintype E]
    (L : E → ℝ) (μ : E → Measure ℝ) (p : E → ℝ) : ℝ :=
  ∑ e, (p e)^2 * (2*mean (μ e)*(L e-mean (μ e))/L e)

end EdgeSpread
-- END SHARED DEFINITIONS

namespace EdgeSpreadChallenge

open EdgeSpread
open scoped BigOperators
open MeasureTheory
variable {E : Type*} [Fintype E] [DecidableEq E]

theorem chord_bound (L x y : ℝ) (hx : x ∈ Set.Icc 0 L)
    (hy : y ∈ Set.Icc 0 L) :
    L*|x-y| ≤ L*(x+y)-2*x*y := by
  sorry

theorem mean_mem_interval (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (L : ℝ) (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc 0 L) :
    mean μ ∈ Set.Icc 0 L := by
  sorry

theorem gini_nonnegative (μ : Measure ℝ) : 0 ≤ gini μ := by
  sorry

theorem gini_upper (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (L : ℝ) (hL : 0 < L) (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc 0 L) :
    gini μ ≤ 2*mean μ*(L-mean μ)/L := by
  sorry

theorem endpointLaw_probability (L q : ℝ) (hq : q ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (endpointLaw L q) := by
  sorry

theorem endpointLaw_support (L q : ℝ) (hL : 0 ≤ L) :
    ∀ᵐ x ∂endpointLaw L q, x ∈ Set.Icc 0 L := by
  sorry

theorem endpoint_exact (L q : ℝ) (hL : 0 ≤ L) (hq : q ∈ Set.Icc 0 1) :
    mean (endpointLaw L q) = q*L ∧
    gini (endpointLaw L q) = 2*q*(1-q)*L := by
  sorry

theorem dirac_exact (m : ℝ) :
    mean (Measure.dirac m) = m ∧ gini (Measure.dirac m) = 0 := by
  sorry

theorem upper_attainment (L m : ℝ) (hL : 0 < L) (hm : m ∈ Set.Icc 0 L) :
    IsProbabilityMeasure (endpointLaw L (m/L)) ∧
    (∀ᵐ x ∂endpointLaw L (m/L), x ∈ Set.Icc 0 L) ∧
    mean (endpointLaw L (m/L)) = m ∧
    gini (endpointLaw L (m/L)) = 2*m*(L-m)/L := by
  sorry

theorem spread_decomposition (c a : E → E → ℝ) (μ : E → Measure ℝ)
    [∀ e, IsProbabilityMeasure (μ e)] (p : E → ℝ)
    (hμ : ∀ e, Integrable (fun x : ℝ => x) (μ e)) :
    spreadDistance c a μ p = meanDistance c a μ p + ∑ e, (p e)^2*gini (μ e) := by
  sorry

theorem spread_bounds (c a : E → E → ℝ) (μ : E → Measure ℝ)
    [∀ e, IsProbabilityMeasure (μ e)] (p L : E → ℝ)
    (hL : ∀ e, 0 < L e)
    (hs : ∀ e, ∀ᵐ x ∂μ e, x ∈ Set.Icc 0 (L e)) :
    0 ≤ spreadDistance c a μ p-meanDistance c a μ p ∧
    spreadDistance c a μ p-meanDistance c a μ p ≤ upperCorrection L μ p := by
  sorry

theorem mean_replacement_attains (c a : E → E → ℝ) (μ : E → Measure ℝ) (p : E → ℝ) :
    spreadDistance c a (fun e => Measure.dirac (mean (μ e))) p = meanDistance c a μ p := by
  sorry

theorem endpoint_replacement_attains (c a : E → E → ℝ) (μ : E → Measure ℝ)
    [∀ e, IsProbabilityMeasure (μ e)] (p L : E → ℝ)
    (hL : ∀ e, 0 < L e)
    (hs : ∀ e, ∀ᵐ x ∂μ e, x ∈ Set.Icc 0 (L e)) :
    spreadDistance c a (fun e => endpointLaw (L e) (mean (μ e)/L e)) p =
      meanDistance c a μ p+upperCorrection L μ p := by
  sorry

theorem spread_mesh_bound (c a : E → E → ℝ) (μ : E → Measure ℝ)
    [∀ e, IsProbabilityMeasure (μ e)] (p L : E → ℝ) (h : ℝ)
    (hp : ∀ e, 0 ≤ p e) (hpsum : ∑ e, p e = 1)
    (hL : ∀ e, 0 < L e ∧ L e ≤ h)
    (hs : ∀ e, ∀ᵐ x ∂μ e, x ∈ Set.Icc 0 (L e)) :
    spreadDistance c a μ p-meanDistance c a μ p ≤ h/2 := by
  sorry

theorem representative_error (c a : E → E → ℝ) (μ : E → Measure ℝ)
    (p r : E → ℝ) (hp : ∀ e, 0 ≤ p e) (hpsum : ∑ e, p e = 1)
    (ha : ∀ e f, e ≠ f → |a e f| ≤ 1) :
    |meanDistance c a μ p-representativeDistance c a p r| ≤
      2*∑ e, p e*|mean (μ e)-r e| := by
  sorry

end EdgeSpreadChallenge
