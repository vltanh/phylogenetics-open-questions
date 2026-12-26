import SupertreeRate.Likelihood

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace SupertreeRate

/-- The compactness step has a completely explicit quantitative form. The
    positive `farGap` is supplied by the minimum on the compact complement of
    the local neighborhood; no rate conclusion is part of the premise. -/
theorem globalize_quadratic (f r radius c farGap diameter : ℝ)
    (hr : 0 ≤ r) (hdiam : r ≤ diameter) (hdiam0 : 0 < diameter)
    (hc : 0 ≤ c) (hgap : 0 ≤ farGap)
    (hnear : r ≤ radius → c * r ^ 2 ≤ f)
    (hfar : radius < r → farGap ≤ f) :
    min c (farGap / diameter ^ 2) * r ^ 2 ≤ f := by
  by_cases h : r ≤ radius
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg r)).trans (hnear h)
  · have hs := (sq_le_sq₀ hr hdiam0.le).2 hdiam
    have hf : min c (farGap / diameter ^ 2) ≤ farGap / diameter ^ 2 := min_le_right _ _
    have hratio : 0 ≤ farGap / diameter ^ 2 := div_nonneg hgap (sq_nonneg _)
    have hd2 : diameter ^ 2 ≠ 0 := pow_ne_zero _ hdiam0.ne'
    calc
      min c (farGap / diameter ^ 2) * r ^ 2 ≤ (farGap / diameter ^ 2) * r ^ 2 :=
        mul_le_mul_of_nonneg_right hf (sq_nonneg _)
      _ ≤ (farGap / diameter ^ 2) * diameter ^ 2 := mul_le_mul_of_nonneg_left hs hratio
      _ = farGap := div_mul_cancel₀ _ hd2
      _ ≤ f := hfar (lt_of_not_ge h)

theorem two_point_error_sum {Ω Θ : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Θ]
    (μ0 μ1 : Measure Ω) [IsProbabilityMeasure μ0] [IsProbabilityMeasure μ1]
    (estimate : Ω → Θ) (theta0 theta1 : Θ) (r tv : ℝ)
    (hsep : 2 * r ≤ dist theta0 theta1)
    (hE : MeasurableSet {x | r ≤ dist (estimate x) theta0})
    (hTV : ∀ E : Set Ω, MeasurableSet E → |μ0.real E - μ1.real E| ≤ tv) :
    1 - tv ≤ μ0.real {x | r ≤ dist (estimate x) theta0} +
      μ1.real {x | r ≤ dist (estimate x) theta1} := by
  let E0 : Set Ω := {x | r ≤ dist (estimate x) theta0}
  let E1 : Set Ω := {x | r ≤ dist (estimate x) theta1}
  have hsub : E0ᶜ ⊆ E1 := by
    intro x hx
    have hx0 : dist (estimate x) theta0 < r := lt_of_not_ge hx
    have ht := dist_triangle theta0 (estimate x) theta1
    rw [dist_comm theta0 (estimate x)] at ht
    change r ≤ dist (estimate x) theta1
    linarith
  have hm := measureReal_mono (μ := μ1) hsub
  have hd := (abs_le.mp (hTV E0ᶜ hE.compl)).2
  have hc := measureReal_add_measureReal_compl (μ := μ0) hE
  simp only [probReal_univ] at hc
  change 1 - tv ≤ μ0.real E0 + μ1.real E1
  linarith

theorem two_point_error_one {Ω Θ : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Θ]
    (μ0 μ1 : Measure Ω) [IsProbabilityMeasure μ0] [IsProbabilityMeasure μ1]
    (estimate : Ω → Θ) (theta0 theta1 : Θ) (r tv : ℝ)
    (hsep : 2 * r ≤ dist theta0 theta1)
    (hE : MeasurableSet {x | r ≤ dist (estimate x) theta0})
    (hTV : ∀ E : Set Ω, MeasurableSet E → |μ0.real E - μ1.real E| ≤ tv) :
    (1 - tv) / 2 ≤ μ0.real {x | r ≤ dist (estimate x) theta0} ∨
    (1 - tv) / 2 ≤ μ1.real {x | r ≤ dist (estimate x) theta1} := by
  have h := two_point_error_sum μ0 μ1 estimate theta0 theta1 r tv hsep hE hTV
  by_cases h0 : (1 - tv) / 2 ≤ μ0.real {x | r ≤ dist (estimate x) theta0}
  · exact Or.inl h0
  · exact Or.inr (by linarith)

/-- Loci that omit the changed pendant taxon contribute zero information. -/
theorem active_locus_information {I : Type*} [Fintype I] [DecidableEq I]
    (active : Finset I) (K : I → ℝ) (C h : ℝ)
    (hzero : ∀ i ∉ active, K i = 0)
    (hactive : ∀ i ∈ active, K i ≤ C * h ^ 2) :
    (∑ i, K i) ≤ (active.card : ℝ) * C * h ^ 2 := by
  have hs : (∑ i, K i) = ∑ i ∈ active, K i := by
    symm
    exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hzero i hi)
  rw [hs]
  have hsum := Finset.sum_le_sum hactive
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  convert hsum using 1 <;> ring

theorem square_root_information_budget (m C h : ℝ)
    (hscale : m * h ^ 2 ≤ 1 / (8 * C)) (hC : 0 < C) :
    m * C * h ^ 2 ≤ 1 / 8 := by
  have h := mul_le_mul_of_nonneg_left hscale hC.le
  have hc : C * (1 / (8 * C)) = 1 / 8 := by field_simp [hC.ne']
  rw [hc] at h
  nlinarith

end SupertreeRate
