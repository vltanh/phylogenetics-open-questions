import BookMedian.Balance

noncomputable section
open scoped BigOperators InnerProductSpace

namespace BookMedian
variable {E V I K : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [Fintype I] [DecidableEq K]

/-- An explicit positive step makes the quadratic upper bound strictly smaller. -/
theorem exists_descent_scale {a r C : ℝ} (ha : 0 ≤ a) (hr : a < r) (hC : 0 ≤ C) :
    ∃ t : ℝ, 0 < t ∧ t * (-r ^ 2 + a * r) + C * t ^ 2 * r ^ 2 < 0 := by
  have hr0 : 0 < r := lt_of_le_of_lt ha hr
  let t := (r - a) / ((C + 1) * r)
  have ht : 0 < t := div_pos (sub_pos.mpr hr) (mul_pos (by linarith) hr0)
  have heq : t * ((C + 1) * r) = r - a := div_mul_cancel₀ _ (by positivity)
  have hbr : -r ^ 2 + a * r + C * t * r ^ 2 = -(t * r ^ 2) := by
    nlinarith
  refine ⟨t, ht, ?_⟩
  calc
    t * (-r ^ 2 + a * r) + C * t ^ 2 * r ^ 2 =
        t * (-r ^ 2 + a * r + C * t * r ^ 2) := by ring
    _ = -(t ^ 2 * r ^ 2) := by rw [hbr]; ring
    _ < 0 := neg_neg_of_pos (mul_pos (sq_pos_of_pos ht) (sq_pos_of_pos hr0))

theorem ray_upper (D : Sample E V I K) (hw : NonnegativeWeights D)
    (x₀ u : E) (j : K) (v : V) {t : ℝ} (ht : 0 ≤ t) :
    loss D j (x₀ + t • u) (t • v) ≤ spineLoss D x₀ +
      t * (⟪tangent D x₀, u⟫_ℝ - ⟪pageVector D x₀ j, v⟫_ℝ +
        outsideMass D x₀ j * ‖v‖ + atomMass D x₀ * pairNorm u v) +
      curvatureCharge D x₀ * t ^ 2 * pairNorm u v ^ 2 := by
  have h := loss_upper D hw x₀ (t • u) j (t • v)
  rw [pairNorm_smul u v ht] at h
  simp only [real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] at h
  rw [pairNorm_sq]
  nlinarith [h]

theorem spine_optimality_iff (D : Sample E V I K) (hw : NonnegativeWeights D)
    (j : K) (x₀ : E) :
    IsSpineMedian D x₀ ↔ ‖tangent D x₀‖ ≤ atomMass D x₀ := by
  constructor
  · intro hmin
    by_contra hn
    have hlt : atomMass D x₀ < ‖tangent D x₀‖ := lt_of_not_ge hn
    obtain ⟨t, ht, hdec⟩ := exists_descent_scale
      (atomMass_nonneg D hw x₀) hlt (curvatureCharge_nonneg D hw x₀)
    have hu := ray_upper D hw x₀ (-tangent D x₀) j (0 : V) (le_of_lt ht)
    simp only [smul_zero, loss_spine, inner_neg_right, real_inner_self_eq_norm_sq,
      inner_zero_right, norm_zero, mul_zero, sub_zero, add_zero,
      pairNorm_zero_right, norm_neg] at hu
    have hm := hmin (x₀ + t • (-tangent D x₀))
    linarith
  · intro hg x
    have hl := loss_lower D hw x₀ (x - x₀) j (0 : V)
    have hx : x₀ + (x - x₀) = x := by abel
    rw [hx] at hl
    simp only [loss_spine, inner_zero_right, norm_zero, mul_zero, sub_zero,
      add_zero, pairNorm_zero_right] at hl
    have hc := neg_le_of_abs_le (abs_real_inner_le_norm (tangent D x₀) (x - x₀))
    have hh := mul_le_mul_of_nonneg_right hg (norm_nonneg (x - x₀))
    linarith

/-- Failure of the certificate produces an explicit strict descent. -/
theorem uncertified_page_improves (D : Sample E V I K) (hw : NonnegativeWeights D)
    (x₀ : E) (hg : ‖tangent D x₀‖ ≤ atomMass D x₀) (j : K)
    (hj : ¬pageCertificate D x₀ j) :
    ∃ x : E, ∃ y : V, loss D j x y < spineLoss D x₀ := by
  let g := tangent D x₀
  let p := pageVector D x₀ j
  let b := slope D x₀ j
  let a := atomMass D x₀
  let r := pairNorm g b
  have hb : b < 0 := certificate_failure_negative D x₀ hg hj
  have hB := outsideMass_nonneg D hw x₀ j
  have hp : 0 < ‖p‖ := by
    dsimp [b, slope] at hb
    dsimp [p]
    linarith
  have har : a < r := by
    have hfail : a < pairNorm g (min b 0) := lt_of_not_ge hj
    rwa [min_eq_left (le_of_lt hb)] at hfail
  let u := -g
  let v := ((-b) / ‖p‖) • p
  have hv : ‖v‖ = -b := by
    dsimp [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (neg_pos.mpr hb) hp)]
    exact div_mul_cancel₀ _ (ne_of_gt hp)
  have hpv : ⟪p, v⟫_ℝ = -b * ‖p‖ := by
    dsimp [v]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp <;> ring
  have huv : pairNorm u v = r := by
    apply (sq_eq_sq₀ (pairNorm_nonneg _ _) (pairNorm_nonneg _ _)).mp
    rw [pairNorm_sq, pairNorm_sq, hv]
    simp [u, Real.norm_eq_abs, sq_abs]
  have hlin : ⟪g, u⟫_ℝ - ⟪p, v⟫_ℝ + outsideMass D x₀ j * ‖v‖ = -r ^ 2 := by
    rw [hv, hpv]
    dsimp [u, r, b, slope]
    rw [inner_neg_right, real_inner_self_eq_norm_sq, pairNorm_sq]
    simp only [Real.norm_eq_abs, sq_abs]
    dsimp [p, g]
    ring
  obtain ⟨t, ht, hdec⟩ := exists_descent_scale
    (atomMass_nonneg D hw x₀) har (curvatureCharge_nonneg D hw x₀)
  have hu := ray_upper D hw x₀ u j v (le_of_lt ht)
  change loss D j (x₀ + t • u) (t • v) ≤ spineLoss D x₀ +
    t * (⟪g, u⟫_ℝ - ⟪p, v⟫_ℝ + outsideMass D x₀ j * ‖v‖ + a * pairNorm u v) +
    curvatureCharge D x₀ * t ^ 2 * pairNorm u v ^ 2 at hu
  rw [hlin, huv] at hu
  exact ⟨x₀ + t • u, t • v, by linarith⟩

theorem page_improvement_iff (D : Sample E V I K) (hw : NonnegativeWeights D)
    (x₀ : E) (hg : ‖tangent D x₀‖ ≤ atomMass D x₀) (j : K) :
    (∃ x : E, ∃ y : V, loss D j x y < spineLoss D x₀) ↔
      ¬pageCertificate D x₀ j := by
  constructor
  · rintro ⟨x, y, h⟩ hc
    exact (not_lt_of_ge (certified_page_minimum D hw x₀ j hc x y)) h
  · exact uncertified_page_improves D hw x₀ hg j

/-- The first branch of the two-program reduction. -/
theorem all_certified_spine_median (D : Sample E V I K) (hw : NonnegativeWeights D)
    (x₀ : E) (j : K) (hc : ∀ k, pageCertificate D x₀ k) :
    IsMedian D j x₀ 0 := by
  intro k x y
  rw [loss_spine]
  exact certified_page_minimum D hw x₀ k (hc k) x y

/-- The second branch: any minimizer of the only failed page is globally optimal.
The page optimum is the output of the second convex program, not a hidden premise
about optimality on other pages. -/
theorem one_page_reduction (D : Sample E V I K) (hw : NonnegativeWeights D)
    (x₀ : E) (hg : ‖tangent D x₀‖ ≤ atomMass D x₀) (j : K)
    (hj : ¬pageCertificate D x₀ j) (x : E) (y : V)
    (hmin : ∀ u v, loss D j x y ≤ loss D j u v) : IsMedian D j x y := by
  intro k u v
  by_cases hkj : k = j
  · subst k
    exact hmin u v
  · have hk : pageCertificate D x₀ k := by
      by_contra hnk
      exact hkj (certificate_failure_unique D hw x₀ hg hnk hj)
    have hbase : loss D j x y ≤ spineLoss D x₀ := by simpa using hmin x₀ 0
    exact hbase.trans (certified_page_minimum D hw x₀ k hk u v)

/-- A failed page contains every global minimizer, including degeneracies. -/
theorem global_median_in_failed_page (D : Sample E V I K) (hw : NonnegativeWeights D)
    (x₀ : E) (hg : ‖tangent D x₀‖ ≤ atomMass D x₀) (j : K)
    (hj : ¬pageCertificate D x₀ j) (k : K) (x : E) (y : V)
    (hm : IsMedian D k x y) : k = j := by
  by_contra hkj
  have hk : pageCertificate D x₀ k := by
    by_contra hnk
    exact hkj (certificate_failure_unique D hw x₀ hg hnk hj)
  obtain ⟨u, v, hu⟩ := uncertified_page_improves D hw x₀ hg j hj
  have hlow := certified_page_minimum D hw x₀ k hk x y
  have hhigh := hm j u v
  linarith

/-- The reduction remains valid after restricting each page to any prescribed
spine and normal sets containing the selected spine point. -/
theorem restricted_one_page_reduction (D : Sample E V I K) (hw : NonnegativeWeights D)
    (X : Set E) (Y : K → Set V) (x₀ : E) (hx₀ : x₀ ∈ X)
    (hy₀ : ∀ k, (0 : V) ∈ Y k)
    (hg : ‖tangent D x₀‖ ≤ atomMass D x₀) (j : K)
    (hj : ¬pageCertificate D x₀ j) (x : E) (y : V)
    (hmin : ∀ u ∈ X, ∀ v ∈ Y j, loss D j x y ≤ loss D j u v) :
    ∀ k u, u ∈ X → ∀ v, v ∈ Y k → loss D j x y ≤ loss D k u v := by
  intro k u hu v hv
  by_cases hkj : k = j
  · subst k
    exact hmin u hu v hv
  · have hk : pageCertificate D x₀ k := by
      by_contra hnk
      exact hkj (certificate_failure_unique D hw x₀ hg hnk hj)
    have hbase : loss D j x y ≤ spineLoss D x₀ := by
      simpa using hmin x₀ hx₀ 0 (hy₀ j)
    exact hbase.trans (certified_page_minimum D hw x₀ k hk u v)

/-- Published nonexpansive retractions can transfer a book certificate to
an ambient metric space. The contraction is an explicit premise. -/
theorem retraction_transfer {T : Type*} (f : T → ℝ) (π : T → T) (s : Set T)
    (hπ : ∀ t, π t ∈ s) (hcontract : ∀ t, f (π t) ≤ f t)
    (m : T) (hmin : ∀ t ∈ s, f m ≤ f t) : ∀ t, f m ≤ f t := by
  intro t
  exact (hmin (π t) (hπ t)).trans (hcontract t)

end BookMedian
end
