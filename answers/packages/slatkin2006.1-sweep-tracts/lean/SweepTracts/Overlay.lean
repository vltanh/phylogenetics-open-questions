module

public import SweepTracts.OverlayDefs
public import SweepTracts.Main

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

private theorem gaps_below (Y : ℝ → Bool) : BddBelow (gaps Y) := by
  exact ⟨0,fun _ h => h.1⟩

/-- `thm:tract` First gap after an open capture interval and pathwise order. -/
theorem overlay_reach (Y : ℝ → Bool) (s : ℝ) (hs : 0 ≤ s)
    (h : (gaps (shifted s Y)).Nonempty) :
    reach Y ≤ reach (cover s Y) ∧ reach (cover s Y) = s + reach (shifted s Y) := by
  have h₁ (t : ℝ) (ht : t ∈ gaps (shifted s Y)) : s+t ∈ gaps (cover s Y) :=
    ⟨add_nonneg hs ht.1,by
      rw [cover, ite_eq_right (not_lt.mpr (le_add_of_nonneg_right ht.1))]
      exact ht.2⟩
  have h₂ (t : ℝ) (ht : t ∈ gaps (cover s Y)) : s ≤ t ∧ Y t = false := by
    have he := ht.2
    by_cases hh : t < s
    · simp [cover,hh] at he
    · simpa [cover,hh,not_lt.mp hh] using he
  obtain ⟨a,ha⟩ := h
  have hc : (gaps (cover s Y)).Nonempty := ⟨_,h₁ _ ha⟩
  unfold reach
  refine ⟨le_csInf hc fun t ht => csInf_le (gaps_below _) ⟨ht.1,(h₂ t ht).2⟩,le_antisymm ?_ ?_⟩
  · rw [← sub_le_iff_le_add']
    refine le_csInf ⟨_,ha⟩ fun t ht => ?_
    rw [sub_le_iff_le_add']
    exact csInf_le (gaps_below _) (h₁ _ ht)
  · refine le_csInf hc fun t ht => ?_
    obtain ⟨hle,hy⟩ := h₂ _ ht
    rw [← le_sub_iff_add_le']
    exact csInf_le (gaps_below _) ⟨sub_nonneg.mpr hle,by simp [shifted,hy]⟩

variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]

/-- `thm:tract` Mean under independent capture and stationary residuals. -/
theorem independent_reach (μ : Measure X) (ν : Measure W)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (S : X → ℝ) (Y : W → ℝ → Bool) (m : ℝ)
    (hs : ∀ x, 0 ≤ S x) (hg : ∀ x y, (gaps (shifted (S x) (Y y))).Nonempty)
    (hi : Integrable S μ)
    (hi' : ∀ x, Integrable (fun y => reach (shifted (S x) (Y y))) ν)
    (hm : ∀ x, (∫ y, reach (shifted (S x) (Y y)) ∂ν) = m) :
    (∫ x, ∫ y, reach (cover (S x) (Y y)) ∂ν ∂μ) = (∫ x, S x ∂μ) + m := by
  have h (x y) := (overlay_reach (Y y) _ (hs x) (hg x y)).2
  simp_rw [h,integral_add (integrable_const _) (hi' _),integral_const,hm]
  simp [integral_add hi (integrable_const m)]

/-- `thm:tract` Factorization of the one-sided transform. -/
theorem independent_transform (μ : Measure X) (ν : Measure W)
    (S : X → ℝ) (Y : W → ℝ → Bool) (z b : ℝ)
    (hs : ∀ x, 0 ≤ S x) (hg : ∀ x y, (gaps (shifted (S x) (Y y))).Nonempty)
    (hm : ∀ x, (∫ y, Real.exp (-z*reach (shifted (S x) (Y y))) ∂ν) = b) :
    (∫ x, ∫ y, Real.exp (-z*reach (cover (S x) (Y y))) ∂ν ∂μ) =
      (∫ x, Real.exp (-z*S x) ∂μ) * b := by
  have h (x y) := (overlay_reach (Y y) _ (hs x) (hg x y)).2
  simp_rw [h,mul_add,Real.exp_add,integral_const_mul,hm,integral_mul_const]

/-- `thm:tract` Expected reach of one exponential boundary. -/
theorem exponential_mean (a : ℝ) (ha : 0 < a) :
    (∫ t in Set.Ioi (0:ℝ), a * (t * Real.exp (-(a*t)))) = 1/a := by
  have he := Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ)<2) ha
  rw [show (2:ℝ)-1 = 1 by norm_num, Real.Gamma_two,mul_one] at he
  simp only [Real.rpow_one] at he
  rw [integral_const_mul,he,Real.rpow_two]
  field_simp

/-- `thm:markov` Conditional mean from the integrated transition probability. -/
theorem markov_mean (a β δ : ℝ) (i : Bool) (ha : 0 < a) (hβ : 0 < β) (hδ : 0 < δ) :
    (∫ t in Set.Ioi (0:ℝ), a * (t * Real.exp (-(a*t)))) +
      (∫ t in Set.Ioi (0:ℝ), a * Real.exp (-a*t) * boundaryConcordance β δ t i / β) =
        oneSideMean a β δ i := by
  let p := stationaryP β δ
  let q := (if i then (1:ℝ) else 0)-p
  have h₀ : 0 < a+β+δ := by positivity
  have he (t : ℝ) : a * Real.exp (-a*t) * boundaryConcordance β δ t i / β =
      (a*p/β) * Real.exp (-a*t) + (a*q/β) * Real.exp (-(a+β+δ)*t) := by
    rw [show -(a+β+δ)*t = -a*t + -(β+δ)*t by ring,Real.exp_add]
    unfold boundaryConcordance q p
    ring
  have h₁ := (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).const_mul (a*p/β)
  have h₂ := (integrableOn_exp_mul_Ioi (neg_neg_of_pos h₀) 0).const_mul (a*q/β)
  simp_rw [he]
  rw [exponential_mean a ha,integral_add h₁ h₂,integral_const_mul,integral_const_mul,
    integral_exp_mul_Ioi (neg_neg_of_pos ha),integral_exp_mul_Ioi (neg_neg_of_pos h₀)]
  simp only [mul_zero,Real.exp_zero,neg_div_neg_eq,oneSideMean]
  unfold q p
  field_simp

/-- `thm:markov` Transform for conditionally independent sides. -/
theorem conditional_transform (a β δ z : ℝ) (i : Bool)
    (ha : 0 < a) (hβ : 0 < β) (hδ : 0 < δ) (hz : 0 ≤ z) :
    let f := fun t : ℝ => a * Real.exp (-(a+z)*t) * (1-z/(β+z)*boundaryConcordance β δ t i)
    (∫ x in Set.Ioi (0:ℝ), ∫ y in Set.Ioi (0:ℝ), f x * f y) =
      markovTransform a β δ z i ^ 2 := by
  have h := markov_capture_transform a β δ z i ha hβ hδ hz
  dsimp only
  simp_rw [integral_const_mul, integral_mul_const, h, sq]

end SweepTracts
