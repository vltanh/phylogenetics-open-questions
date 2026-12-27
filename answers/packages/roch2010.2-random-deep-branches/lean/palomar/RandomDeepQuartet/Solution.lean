import RandomDeepQuartet.Model

open MeasureTheory RandomDeepQuartet
open scoped BigOperators

namespace RandomDeepQuartetChallenge

theorem branching_moment_recursions {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (e : Environment Ω) (he : admissible μ e)
    (hgrowth : branchingMean μ e < growth μ e ^ 2) (h : ℕ) :
    (∫ ω, cascade μ e h ω ∂μ) = 1 ∧
    (∫ ω, cascade μ e (h + 1) ω ^ 2 ∂μ) =
      cascadeRatio μ e * (∫ ω, cascade μ e h ω ^ 2 ∂μ) + crossTerm μ e ∧
    siteMoment μ e (h + 1) = siteRatio μ e * siteMoment μ e h + crossTerm μ e ∧
    siteMoment μ e h ≤ max 1 (crossTerm μ e / (1 - siteRatio μ e)) := by
  sorry

theorem cascade_uniform_lower_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (e : Environment Ω) (he : admissible μ e)
    (hgrowth : branchingMean μ e < growth μ e ^ 2) (η : ℝ) (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ ∀ h,
      0 < (μ {ω | 0 < generation e h [] ω}).toReal ∧
      (μ {ω | 0 < generation e h [] ω ∧ cascade μ e h ω < a}).toReal ≤
        η * (μ {ω | 0 < generation e h [] ω}).toReal := by
  sorry

theorem quartet_product_stability (q : Split) (pendant w : Fin 4 → ℝ)
    (c : PairEstimates) («λ» f t : ℝ) (hRate : 0 < «λ») (hf : 0 < f)
    (ht : f ≤ t) (hw : ∀ i, 0 < w i)
    (hclose : ∀ i j, i < j →
      |c i j - meanCorrelation q pendant w «λ» t i j| ≤
        relativeTolerance «λ» f * meanCorrelation q pendant w «λ» t i j) :
    chooseSplit c = q := by
  sorry

theorem quartet_risk_from_moments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (q : Split) (pendant : Fin 4 → ℝ)
    (w : Ω → Fin 4 → ℝ) (estimate : Ω → PairEstimates)
    (k : ℕ) («λ» f t D a M s η : ℝ)
    (hk : 0 < k) (hRate : 0 < «λ») (hf : 0 < f) (ht : f ≤ t)
    (ha : 0 < a) (hs : 0 < s) (hD : ∀ i j, i < j → pathLength q pendant t i j ≤ D)
    (hmeas : ∀ i, Measurable (fun ω => w ω i))
    (hobs : ∀ i j, Measurable (fun ω => estimate ω i j))
    (hlow : (μ {ω | ∃ i, w ω i < a}).toReal ≤ η)
    (hmse : ∀ i j, i < j →
      Integrable (fun ω =>
        (estimate ω i j - meanCorrelation q pendant (w ω) «λ» t i j) ^ 2) μ ∧
      (∫ ω, (estimate ω i j - meanCorrelation q pendant (w ω) «λ» t i j) ^ 2 ∂μ) ≤
        M ^ 2 / (s ^ 4 * k)) :
    (μ {ω | chooseSplit (estimate ω) ≠ q}).toReal ≤
      η + 6 * M ^ 2 * Real.exp (2 * «λ» * D) /
        (s ^ 4 * k * a ^ 4 * relativeTolerance «λ» f ^ 2) := by
  sorry

theorem long_cutset_product_bound {X : Type*} [Fintype X]
    (common left right : X → ℝ)
    (hc : probabilityMass common) (hl : probabilityMass left) (hr : probabilityMass right)
    (h k : ℕ) :
    let a : ℝ := (1 - (1 / 2 : ℝ) ^ h) ^ 8
    let p : (Fin k → X) → ℝ := fun x => ∏ i, (a * common (x i) + (1 - a) * left (x i))
    let q : (Fin k → X) → ℝ := fun x => ∏ i, (a * common (x i) + (1 - a) * right (x i))
    totalVariation p q ≤ 32 * (k : ℝ) / (4 * (2 : ℝ) ^ h) := by
  sorry

end RandomDeepQuartetChallenge
