import Mathlib

open scoped Topology

set_option autoImplicit false

namespace BinaryComplexityZero

open MeasureTheory
open scoped BigOperators ENNReal

def symmetricLaw (μ : Measure ℝ) : Prop :=
  μ Set.univ = 1 ∧ μ ((Set.Icc (-1 : ℝ) 1)ᶜ) = 0 ∧
    Measure.map (fun x : ℝ => -x) μ = μ

noncomputable def pairLaw (μ ν : Measure ℝ) : Measure (ℝ × ℝ) := μ.prod ν

noncomputable def productLaw (k : ℕ) (μ : Measure ℝ) : Measure (Fin k → ℝ) :=
  Measure.pi (fun _ : Fin k => μ)

noncomputable def mix (t : ℝ) (μ ν : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • ν

noncomputable def twoPoint (a : ℝ) : Measure ℝ :=
  mix (1 / 2) (Measure.dirac (-a)) (Measure.dirac a)

noncomputable def moment (r : ℕ) (μ : Measure ℝ) : ℝ :=
  ∫ x, x^r ∂μ

noncomputable def edgeRatio (θ a b : ℝ) : ℝ := 1 + θ * a * b

noncomputable def products {k : ℕ} (θ : ℝ) (m : Fin k → ℝ) : ℝ × ℝ :=
  (∏ i : Fin k, (1 + θ * m i), ∏ i : Fin k, (1 - θ * m i))

noncomputable def vertexRatio {k : ℕ} (θ : ℝ) (m : Fin k → ℝ) : ℝ :=
  let z := products θ m
  (z.1 + z.2) / 2

noncomputable def parentPosterior {k : ℕ} (θ : ℝ) (m : Fin k → ℝ) : ℝ :=
  let z := products θ m
  (z.1 - z.2) / (z.1 + z.2)

noncomputable def update (k : ℕ) (θ : ℝ) (μ : Measure ℝ) : Measure ℝ :=
  Measure.map (parentPosterior (k := k) θ)
    ((productLaw k μ).withDensity fun m => ENNReal.ofReal (vertexRatio θ m))

noncomputable def boundaryLaw (k : ℕ) (θ : ℝ) : ℕ → Measure ℝ
  | 0 => twoPoint 1
  | n + 1 => update k θ (boundaryLaw k θ n)

def actualLimit (k : ℕ) (θ : ℝ) (μ : Measure ℝ) : Prop :=
  symmetricLaw μ ∧ ∀ r : ℕ,
    Filter.Tendsto (fun n => moment r (boundaryLaw k θ n))
      Filter.atTop (𝓝 (moment r μ))

noncomputable def logWeight (t : ℝ) : ℝ := t * Real.log t

noncomputable def complexity (k : ℕ) (θ : ℝ) (μ : Measure ℝ) : ℝ :=
  (((k : ℝ) + 1) / 2) *
    (∫ v : ℝ × ℝ, logWeight (edgeRatio θ v.1 v.2) ∂(pairLaw μ μ)) -
    (∫ m : Fin (k + 1) → ℝ, logWeight (vertexRatio θ m) ∂(productLaw (k + 1) μ))

noncomputable def optimalValue (k : ℕ) (θ : ℝ) : ℝ :=
  sInf {x : ℝ | ∃ μ : Measure ℝ, symmetricLaw μ ∧ x = complexity k θ μ}

noncomputable def distanceAboveCritical (k : ℕ) (θ : ℝ) : ℝ := (k : ℝ) * θ^2 - 1

noncomputable def cubicCoefficient (k : ℕ) : ℝ :=
  -((k : ℝ) * (k + 1)) / (12 * ((k : ℝ) - 1)^2)

end BinaryComplexityZero
