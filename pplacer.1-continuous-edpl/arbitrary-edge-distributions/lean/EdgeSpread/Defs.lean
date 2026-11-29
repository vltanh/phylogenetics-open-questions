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
