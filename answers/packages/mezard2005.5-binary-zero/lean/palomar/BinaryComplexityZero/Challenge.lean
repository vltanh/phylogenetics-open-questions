import Mathlib

open scoped Topology

set_option autoImplicit false

namespace BinaryComplexityZeroChallenge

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


open MeasureTheory Filter
open scoped BigOperators

theorem descent_direction (k : ℕ) (θ : ℝ) (μ : Measure ℝ)
    (hμ : symmetricLaw μ) (hθ : 0 < θ ∧ θ ≤ 1) :
    HasDerivWithinAt (fun t => complexity k θ (mix t μ (update k θ μ)))
      (-((k : ℝ) + 1) * ∑' j : ℕ,
        θ^(2*j+2) * (moment (2*j+2) μ - moment (2*j+2) (update k θ μ))^2 /
          ((2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1)))
      (Set.Ici 0) 0 := by
  sorry

theorem two_point_quartic (k : ℕ) (θ : ℝ) (hθ : |θ| ≤ 1) :
    Tendsto (fun a : ℝ => complexity k θ (twoPoint a) / a^4)
      (𝓝[Set.Ioi 0] 0)
      (𝓝 ((((k : ℝ) + 1) / 4) * θ^2 * (1 - (k : ℝ) * θ^2))) := by
  sorry

theorem actual_is_global_minimum (k : ℕ) (hk : 2 ≤ k) (θ : ℝ) (hθ : |θ| ≤ 1)
    (μ : Measure ℝ) (hμ : actualLimit k θ μ) :
    complexity k θ μ = optimalValue k θ ∧
      (∀ ν : Measure ℝ, symmetricLaw ν → complexity k θ μ ≤ complexity k θ ν) ∧
      (θ ≠ 0 → ∀ ν : Measure ℝ, symmetricLaw ν →
        complexity k θ ν = optimalValue k θ → ν = μ) := by
  sorry

theorem binary_zero_set (k : ℕ) (hk : 2 ≤ k) (θ : ℝ) (hθ : |θ| ≤ 1)
    (μ : Measure ℝ) (hμ : actualLimit k θ μ) :
    (complexity k θ μ = 0 ↔ (k : ℝ) * θ^2 ≤ 1) ∧
      (complexity k θ μ < 0 ↔ 1 < (k : ℝ) * θ^2) ∧
      (μ = Measure.dirac 0 ↔ (k : ℝ) * θ^2 ≤ 1) := by
  sorry

theorem optimal_derivative (k : ℕ) (hk : 2 ≤ k) (θ : ℝ) (hθ : 0 < θ ∧ θ < 1)
    (μ : Measure ℝ) (hμ : actualLimit k θ μ) :
    HasDerivAt (optimalValue k)
      (-(((k : ℝ) + 1) / 2) *
        (∫ z : ℝ × ℝ, z.1 * z.2 * Real.log (edgeRatio θ z.1 z.2) ∂(pairLaw μ μ)))
      θ ∧ ContinuousOn (optimalValue k) (Set.Icc 0 1) ∧
      StrictAntiOn (optimalValue k) (Set.Ioo (1 / Real.sqrt (k : ℝ)) 1) := by
  sorry

theorem critical_second_moment_and_cubic (k : ℕ) (hk : 2 ≤ k)
    (θ : ℕ → ℝ) (hθ : ∀ᶠ n in atTop, 0 ≤ θ n ∧ θ n ≤ 1 ∧
      0 < distanceAboveCritical k (θ n))
    (hlim : Tendsto (fun n => distanceAboveCritical k (θ n)) atTop (𝓝 0))
    (μ : ℕ → Measure ℝ) (hμ : ∀ᶠ n in atTop, actualLimit k (θ n) (μ n)) :
    Tendsto (fun n => moment 2 (μ n) / distanceAboveCritical k (θ n))
      atTop (𝓝 ((k : ℝ) / ((k : ℝ) - 1))) ∧
    Tendsto (fun n => complexity k (θ n) (μ n) / (distanceAboveCritical k (θ n))^3)
      atTop (𝓝 (cubicCoefficient k)) := by
  sorry

theorem finite_coordinate_zero_set (k : ℕ) (hk : 2 ≤ k) (r : ℕ)
    (θ : Fin r → ℝ) (hθ : ∀ j, |θ j| ≤ 1)
    (μ : Fin r → Measure ℝ) (hμ : ∀ j, actualLimit k (θ j) (μ j)) :
    ((∑ j : Fin r, complexity k (θ j) (μ j)) = 0 ↔
      ∀ j, (k : ℝ) * (θ j)^2 ≤ 1) := by
  sorry

end BinaryComplexityZeroChallenge
