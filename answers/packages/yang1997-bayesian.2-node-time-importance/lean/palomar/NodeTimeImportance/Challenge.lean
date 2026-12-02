import NodeTimeImportance.Defs

open MeasureTheory NodeTimeImportance
open scoped BigOperators ENNReal

namespace NodeTimeImportanceChallenge

/-- Proposition 1, the change of coordinates, its inverse and the age chamber. -/
theorem order_coordinates {d : ℕ} (quantile : ℝ → ℝ)
    (hmono : StrictMonoOn quantile (Set.Ioo 0 1))
    (hmap : Set.MapsTo quantile (Set.Ioo 0 1) (Set.Ioo 0 1)) :
    (∀ v ∈ cube d, ordered v ∈ chamber d ∧ ratios (ordered v) = v ∧
      times quantile v ∈ chamber d) ∧
    (∀ u ∈ chamber d, ratios u ∈ cube d ∧ ordered (ratios u) = u) := by
  sorry

/-- Proposition 1, independent Beta(j,1) factors give the uniform order-statistic law. -/
theorem order_measure (d : ℕ) :
    Measure.map ordered (ratioPrior d) = uniformOrderLaw d := by
  sorry

section Importance

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- Theorem 2, unbiasedness and finite second moment of the defensive estimate. -/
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

/-- Theorem 2, convexity bounds the relative variance at a mixture. -/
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

/-- Proposition 3, bounded distortion implies relative-variance comparison. -/
theorem perturbed_likelihood (p L L₀ : Ω → ℝ) (a b δ : ℝ)
    (hp : Density μ p) (hL : Measurable L) (hL₀ : Measurable L₀)
    (hnonneg : ∀ᵐ x ∂μ, 0 ≤ L₀ x) (ha : 0 < a) (hab : a ≤ b)
    (hδ : δ ∈ Set.Ioo 0 1)
    (hbound : ∀ᵐ x ∂μ, a * L₀ x ≤ L x ∧ L x ≤ b * L₀ x)
    (hZ₀ : 0 < evidence μ p L₀)
    (hfirst : Integrable (fun x => L₀ x * p x) μ)
    (hsecond : Integrable (fun x => (L₀ x)^2 * p x) μ) :
    let g := fun x => L₀ x * p x / evidence μ p L₀
    let R := b / a
    relativeVariation μ p L g ≤ (R - 1)^2 / (4 * R) ∧
    (1 + relativeVariation μ p L₀ p) / R^2 - 1 ≤ relativeVariation μ p L p ∧
    ((R - 1)^2 / (4 * R) < (1 + relativeVariation μ p L₀ p) / R^2 - 1 →
      relativeVariation μ p L (mix δ p g) < relativeVariation μ p L p) := by
  sorry

end Importance

/-- Theorem 4, evidence, prior variance and the normalized product-beta tilt. -/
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

/-- Corollary 5, the full-data likelihood on a clock tree partitioned into tip cherries. -/
theorem cherry_clock_tilt {d n c N : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (tree : RankedTree d n V) (cherries : Cherries tree c)
    (rate : ℝ) (hRate : 0 < rate) (data : Fin N → Fin n → Bool)
    (hOpp : ∀ i j, data i (cherries.left j) ≠ data i (cherries.right j))
    (v : Coordinates d) (hv : v ∈ cube d) :
    let birth := 4 * rate
    let base := ((1 - Real.exp (-birth)) / 4) ^ (c * N)
    dataLikelihood tree rate (times (yuleQuantile birth) v) data =
      monomial base (cherryExponents cherries N) v := by
  sorry

/-- Corollary 5, complete three-tip sites with opposite states in their sister pair. -/
theorem trio_clock_tilt {N : ℕ} (birth : ℝ) (hBirth : 0 < birth)
    (data : Fin N → Bool × Bool × Bool) (hOpp : ∀ i, (data i).1 ≠ (data i).2.1) :
    let L := fun v : Coordinates 1 => ∏ i : Fin N, trioSite (birth / 4)
      (yuleQuantile birth (v 0)) (data i).1 (data i).2.1 (data i).2.2
    let p := priorDensity (d := 1)
    (∀ v ∈ cube 1, L v = (((1 - Real.exp (-birth)) / 8) * v 0)^N) ∧
    evidence (cubeVolume 1) p L = ((1 - Real.exp (-birth)) / 8)^N / (N + 1 : ℝ) ∧
    relativeVariation (cubeVolume 1) p L p = (N : ℝ)^2 / (2 * N + 1 : ℝ) := by
  sorry

/-- The rate perturbation after Corollary 5, for each discordant cherry. -/
theorem clock_rate_ratio (birth rate t : ℝ) (hBirth : 0 < birth)
    (hRate : 0 < rate) (ht : 0 < t) :
    let gamma := (4 * rate) / birth
    let quotient := cherryTerm rate t / cherryTerm (birth / 4) t
    min 1 gamma ≤ quotient ∧ quotient ≤ max 1 gamma := by
  sorry

end NodeTimeImportanceChallenge
