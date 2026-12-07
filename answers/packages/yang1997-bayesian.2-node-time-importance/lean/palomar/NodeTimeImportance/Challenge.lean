import NodeTimeImportance.Defs

open MeasureTheory NodeTimeImportance
open scoped BigOperators ENNReal

namespace NodeTimeImportanceChallenge

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

theorem order_coordinates {d : ℕ} (quantile : ℝ → ℝ)
    (hmono : StrictMonoOn quantile (Set.Ioo 0 1))
    (hmap : Set.MapsTo quantile (Set.Ioo 0 1) (Set.Ioo 0 1)) :
    (∀ v ∈ cube d, ordered v ∈ chamber d ∧ ratios (ordered v) = v ∧
      times quantile v ∈ chamber d) ∧
    (∀ u ∈ chamber d, ratios u ∈ cube d ∧ ordered (ratios u) = u) := by
  sorry

theorem defensive_estimator (p g L : Ω → ℝ) (δ : ℝ)
    (hp : Density μ p) (hg : Density μ g) (hδ : δ ∈ Set.Ioo 0 1)
    (hL : Measurable L) (hnonneg : ∀ᵐ x ∂μ, 0 ≤ L x)
    (hfirst : Integrable (fun x => L x * p x) μ)
    (hsecond : Integrable (fun x => (L x)^2 * p x) μ) :
    let q := mix δ p g
    (∫ x, weight p L q x * q x ∂μ) = evidence μ p L ∧
    Integrable (fun x => (weight p L q x)^2 * q x) μ ∧
    (∫ x, (weight p L q x)^2 * q x ∂μ) ≤ (∫ x, (L x)^2 * p x ∂μ) / δ := by
  sorry

theorem defensive_relative_variance (p g L : Ω → ℝ) (δ : ℝ)
    (hp : Density μ p) (hg : Density μ g) (hδ : δ ∈ Set.Ioo 0 1)
    (hL : Measurable L) (hnonneg : ∀ᵐ x ∂μ, 0 ≤ L x)
    (hZ : 0 < evidence μ p L)
    (hcover : ∀ᵐ x ∂μ, 0 < L x * p x → 0 < g x)
    (hp2 : Integrable (fun x => (L x)^2 * p x) μ)
    (hg2 : Integrable (fun x => (L x * p x)^2 / g x) μ) :
    relativeVariation μ p L (mix δ p g) ≤
      δ * relativeVariation μ p L p + (1 - δ) * relativeVariation μ p L g := by
  sorry

theorem monomial_guide {d : ℕ} (C δ : ℝ) (a : Coordinates d)
    (hC : 0 < C) (hδ : δ ∈ Set.Ioo 0 1) (ha : ∀ j, 0 ≤ a j) :
    let p := priorDensity (d := d)
    let L := monomial C a
    let g := tiltedDensity a
    let V := relativeVariation (cubeVolume d) p L p
    evidence (cubeVolume d) p L =
      C * ∏ j : Fin d, (j.val + 1 : ℝ) / ((j.val + 1 : ℝ) + cumulative a j) ∧
    1 + V = ∏ j : Fin d,
      ((j.val + 1 : ℝ) + cumulative a j)^2 /
        ((j.val + 1 : ℝ) * ((j.val + 1 : ℝ) + 2 * cumulative a j)) ∧
    (∀ v ∈ cube d, L v * p v / evidence (cubeVolume d) p L = g v) ∧
    relativeVariation (cubeVolume d) p L (mix δ p g) ≤ δ * V ∧
    ((∃ j, 0 < a j) → relativeVariation (cubeVolume d) p L (mix δ p g) < V) := by
  sorry

theorem trio_clock_tilt {N : ℕ} (birth : ℝ) (hBirth : 0 < birth)
    (data : Fin N → Bool × Bool × Bool) (hOpp : ∀ i, (data i).1 ≠ (data i).2.1) :
    let L := fun v : Coordinates 1 => ∏ i : Fin N, trioSite (birth / 4)
      (yuleQuantile birth (v 0)) (data i).1 (data i).2.1 (data i).2.2
    let p := priorDensity (d := 1)
    (∀ v ∈ cube 1, L v = (((1 - Real.exp (-birth)) / 8) * v 0)^N) ∧
    evidence (cubeVolume 1) p L = ((1 - Real.exp (-birth)) / 8)^N / (N + 1 : ℝ) ∧
    relativeVariation (cubeVolume 1) p L p = (N : ℝ)^2 / (2 * N + 1 : ℝ) := by
  sorry

theorem clock_rate_ratio (birth rate t : ℝ) (hBirth : 0 < birth)
    (hRate : 0 < rate) (ht : 0 < t) :
    let gamma := (4 * rate) / birth
    let quotient := cherryTerm rate t / cherryTerm (birth / 4) t
    min 1 gamma ≤ quotient ∧ quotient ≤ max 1 gamma := by
  sorry

end NodeTimeImportanceChallenge
