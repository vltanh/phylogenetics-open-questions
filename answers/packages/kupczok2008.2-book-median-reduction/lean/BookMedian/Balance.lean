import BookMedian.Bounds

noncomputable section
open scoped BigOperators InnerProductSpace

namespace BookMedian
variable {E V I K : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [Fintype I] [DecidableEq K]

theorem pageVector_le_mass (D : Sample E V I K) (hw : NonnegativeWeights D)
    (x₀ : E) (j : K) : ‖pageVector D x₀ j‖ ≤ pageMass D x₀ j := by
  calc
    ‖pageVector D x₀ j‖ ≤ ∑ i, ‖if D.page i = j then
        (D.weight i / radius D x₀ i) • D.normal i else 0‖ := norm_sum_le _ _
    _ = pageMass D x₀ j := by
      apply Finset.sum_congr rfl
      intro i _
      have hq : 0 ≤ D.weight i / radius D x₀ i := div_nonneg (hw i) (radius_nonneg D x₀ i)
      by_cases hij : D.page i = j <;> simp [hij, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i),
        abs_of_nonneg (radius_nonneg D x₀ i)]

theorem pageMass_nonneg (D : Sample E V I K) (hw : NonnegativeWeights D)
    (x₀ : E) (j : K) : 0 ≤ pageMass D x₀ j := by
  exact (norm_nonneg _).trans (pageVector_le_mass D hw x₀ j)

theorem outsideMass_nonneg (D : Sample E V I K) (hw : NonnegativeWeights D)
    (x₀ : E) (j : K) : 0 ≤ outsideMass D x₀ j := by
  unfold outsideMass
  apply sub_nonneg.mpr
  apply Finset.sum_le_sum
  intro i _
  have h : 0 ≤ D.weight i / radius D x₀ i * ‖D.normal i‖ :=
    mul_nonneg (div_nonneg (hw i) (radius_nonneg D x₀ i)) (norm_nonneg _)
  by_cases hij : D.page i = j <;> simp [hij, h]

theorem two_pageMass_le_total (D : Sample E V I K) (hw : NonnegativeWeights D)
    (x₀ : E) {j k : K} (hjk : j ≠ k) :
    pageMass D x₀ j + pageMass D x₀ k ≤ totalMass D x₀ := by
  rw [pageMass, pageMass, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h : 0 ≤ D.weight i / radius D x₀ i * ‖D.normal i‖ :=
    mul_nonneg (div_nonneg (hw i) (radius_nonneg D x₀ i)) (norm_nonneg _)
  by_cases hij : D.page i = j
  · have hik : D.page i ≠ k := by simpa [hij] using hjk
    simp [hij, hik, hjk, hjk.symm]
  · by_cases hik : D.page i = k <;> simp [hij, hik, h, hjk, hjk.symm]

/-- At most one normal page has a negative radial first-order coefficient. -/
theorem negative_slope_unique (D : Sample E V I K) (hw : NonnegativeWeights D)
    (x₀ : E) {j k : K} (hj : slope D x₀ j < 0) (hk : slope D x₀ k < 0) : j = k := by
  by_contra hjk
  have hm := two_pageMass_le_total D hw x₀ hjk
  have hjv := pageVector_le_mass D hw x₀ j
  have hkv := pageVector_le_mass D hw x₀ k
  dsimp [slope, outsideMass] at hj hk
  linarith

theorem certificate_failure_negative (D : Sample E V I K) (x₀ : E)
    (hg : ‖tangent D x₀‖ ≤ atomMass D x₀) {j : K}
    (hj : ¬pageCertificate D x₀ j) : slope D x₀ j < 0 := by
  by_contra hn
  have hb : 0 ≤ slope D x₀ j := le_of_not_gt hn
  apply hj
  simpa [pageCertificate, min_eq_right hb] using hg

theorem certificate_failure_unique (D : Sample E V I K) (hw : NonnegativeWeights D)
    (x₀ : E) (hg : ‖tangent D x₀‖ ≤ atomMass D x₀) {j k : K}
    (hj : ¬pageCertificate D x₀ j) (hk : ¬pageCertificate D x₀ k) : j = k :=
  negative_slope_unique D hw x₀
    (certificate_failure_negative D x₀ hg hj) (certificate_failure_negative D x₀ hg hk)

theorem halfspace_support (g u : E) (a b t : ℝ) (ht : 0 ≤ t)
    (h : pairNorm g (min b 0) ≤ a) :
    0 ≤ ⟪g, u⟫_ℝ + b * t + a * pairNorm u t := by
  have hc := neg_le_of_abs_le (abs_real_inner_le_norm (pair g (min b 0)) (pair u t))
  have hc' : -(pairNorm g (min b 0) * pairNorm u t) ≤
      ⟪g, u⟫_ℝ + (min b 0) * t := by
    simpa [pairNorm, pair, WithLp.prod_inner_apply, Real.inner_apply, mul_comm] using hc
  have hm := mul_le_mul_of_nonneg_right h (pairNorm_nonneg u t)
  have hb := mul_le_mul_of_nonneg_right (min_le_left b 0) ht
  linarith

theorem certified_page_minimum (D : Sample E V I K) (hw : NonnegativeWeights D)
    (x₀ : E) (j : K) (hc : pageCertificate D x₀ j) (x : E) (y : V) :
    spineLoss D x₀ ≤ loss D j x y := by
  have hl := loss_lower D hw x₀ (x - x₀) j y
  have hp := real_inner_le_norm (pageVector D x₀ j) y
  have hs := halfspace_support (tangent D x₀) (x - x₀) (atomMass D x₀)
    (slope D x₀ j) ‖y‖ (norm_nonneg _) hc
  rw [pairNorm_norm_right] at hs
  have hx : x₀ + (x - x₀) = x := by abel
  rw [hx] at hl
  dsimp [slope] at hs
  linarith


/-- Quantitative lower bound, including equality and zero-weight cases. -/
theorem page_gap (D : Sample E V I K) (hw : NonnegativeWeights D)
    (x₀ : E) (j : K) (x : E) (y : V) :
    spineLoss D x₀ + (atomMass D x₀ -
      pairNorm (tangent D x₀) (min (slope D x₀ j) 0)) * pairNorm (x - x₀) y ≤
      loss D j x y := by
  have hl := loss_lower D hw x₀ (x - x₀) j y
  have hp := real_inner_le_norm (pageVector D x₀ j) y
  have hs := halfspace_support (tangent D x₀) (x - x₀)
    (pairNorm (tangent D x₀) (min (slope D x₀ j) 0))
    (slope D x₀ j) ‖y‖ (norm_nonneg _) le_rfl
  rw [pairNorm_norm_right] at hs
  have hx : x₀ + (x - x₀) = x := by abel
  rw [hx] at hl
  dsimp [slope] at hs ⊢
  nlinarith

/-- A strict certificate rules out every other minimizer on its page. -/
theorem strict_certificate_unique (D : Sample E V I K) (hw : NonnegativeWeights D)
    (x₀ : E) (j : K)
    (hc : pairNorm (tangent D x₀) (min (slope D x₀ j) 0) < atomMass D x₀)
    (x : E) (y : V) (heq : loss D j x y = spineLoss D x₀) :
    x = x₀ ∧ y = 0 := by
  have hg := page_gap D hw x₀ j x y
  have hn := pairNorm_nonneg (x - x₀) y
  have hz : pairNorm (x - x₀) y = 0 := by rw [heq] at hg; nlinarith
  obtain ⟨hx, hy⟩ := (pairNorm_eq_zero_iff _ _).mp hz
  exact ⟨sub_eq_zero.mp hx, hy⟩

theorem pageCertificate_iff_scalar (D : Sample E V I K) (hw : NonnegativeWeights D)
    (x₀ : E) (hg : ‖tangent D x₀‖ ≤ atomMass D x₀) (j : K) :
    pageCertificate D x₀ j ↔
      -Real.sqrt (atomMass D x₀ ^ 2 - ‖tangent D x₀‖ ^ 2) ≤ slope D x₀ j := by
  have ha := atomMass_nonneg D hw x₀
  have hgn := norm_nonneg (tangent D x₀)
  have hh : 0 ≤ atomMass D x₀ ^ 2 - ‖tangent D x₀‖ ^ 2 := by nlinarith
  have hs := Real.sq_sqrt hh
  have hsn := Real.sqrt_nonneg (atomMass D x₀ ^ 2 - ‖tangent D x₀‖ ^ 2)
  unfold pageCertificate
  rw [← sq_le_sq₀ (pairNorm_nonneg _ _) ha, pairNorm_sq]
  simp only [Real.norm_eq_abs, sq_abs]
  by_cases hb : slope D x₀ j ≤ 0
  · rw [min_eq_left hb]
    constructor <;> intro h <;> nlinarith
  · have hb' := le_of_lt (lt_of_not_ge hb)
    rw [min_eq_right hb']
    constructor <;> intro h <;> nlinarith

end BookMedian
end
