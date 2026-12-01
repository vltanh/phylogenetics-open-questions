import BookMedian.NormBounds

noncomputable section
open scoped BigOperators InnerProductSpace

namespace BookMedian
variable {E V I K : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [Fintype I] [DecidableEq K]

theorem radius_nonneg (D : Sample E V I K) (x₀ : E) (i : I) :
    0 ≤ radius D x₀ i := pairNorm_nonneg _ _

theorem radius_zero (D : Sample E V I K) (x₀ : E) (i : I)
    (h : radius D x₀ i = 0) : x₀ = D.spine i ∧ D.normal i = 0 := by
  obtain ⟨hx, hy⟩ := (pairNorm_eq_zero_iff _ _).mp h
  exact ⟨sub_eq_zero.mp hx, hy⟩

@[simp] theorem distance_spine (D : Sample E V I K) (j : K) (x₀ : E) (i : I) :
    distance D j x₀ 0 i = radius D x₀ i := by
  by_cases hij : D.page i = j <;> simp [distance, radius, hij]

@[simp] theorem loss_spine (D : Sample E V I K) (j : K) (x₀ : E) :
    loss D j x₀ 0 = spineLoss D x₀ := by simp [loss, spineLoss]

theorem atomMass_nonneg (D : Sample E V I K) (hw : NonnegativeWeights D) (x₀ : E) :
    0 ≤ atomMass D x₀ := by
  apply Finset.sum_nonneg
  intro i _
  have hwi := hw i
  split_ifs <;> positivity

theorem curvatureCharge_nonneg (D : Sample E V I K) (hw : NonnegativeWeights D) (x₀ : E) :
    0 ≤ curvatureCharge D x₀ := by
  apply Finset.sum_nonneg
  intro i _
  exact div_nonneg (hw i) (mul_nonneg (by norm_num) (radius_nonneg D x₀ i))

/-- Each actual distance has a supporting affine term and the exact atom term. -/
theorem point_lower (D : Sample E V I K) (hw : NonnegativeWeights D)
    (x₀ u : E) (j : K) (v : V) (i : I) :
    D.weight i * radius D x₀ i + linearTerm D x₀ j u v i +
      (if radius D x₀ i = 0 then D.weight i else 0) * pairNorm u v ≤
      D.weight i * distance D j (x₀ + u) v i := by
  by_cases hz : radius D x₀ i = 0
  · obtain ⟨hx, hy⟩ := radius_zero D x₀ i hz
    by_cases hij : D.page i = j <;>
      simp [hz, linearTerm, distance, hij, hx, hy, radius, add_sub_cancel_left]
  · dsimp [radius] at hz
    have hr : 0 < radius D x₀ i := lt_of_le_of_ne (radius_nonneg D x₀ i) (Ne.symm hz)
    by_cases hij : D.page i = j
    · have h := pairNorm_support (x₀ - D.spine i) u (-D.normal i) v
        (by simpa [radius] using hr)
      have hm := mul_le_mul_of_nonneg_left h (hw i)
      convert hm using 1 <;> simp [linearTerm, distance, hij, hz, radius, inner_neg_left,
        show x₀ + u - D.spine i = (x₀ - D.spine i) + u by abel,
        show v - D.normal i = -D.normal i + v by abel, mul_add,
        div_mul_eq_mul_div, mul_div_assoc, add_div, sub_div, neg_div, mul_neg, mul_comm, mul_left_comm, mul_assoc] <;> ring
    · have h := pairNorm_support (x₀ - D.spine i) u (‖D.normal i‖ : ℝ) (‖v‖ : ℝ)
        (by simpa [radius] using hr)
      have hm := mul_le_mul_of_nonneg_left h (hw i)
      convert hm using 1 <;> simp [linearTerm, distance, hij, hz, radius,
        show x₀ + u - D.spine i = (x₀ - D.spine i) + u by abel,
        mul_add, div_mul_eq_mul_div, mul_div_assoc, add_div, sub_div, neg_div, mul_neg, mul_comm, mul_left_comm, mul_assoc, add_comm, Real.inner_apply] <;> ring

theorem point_upper (D : Sample E V I K) (hw : NonnegativeWeights D)
    (x₀ u : E) (j : K) (v : V) (i : I) :
    D.weight i * distance D j (x₀ + u) v i ≤
      D.weight i * radius D x₀ i + linearTerm D x₀ j u v i +
      (if radius D x₀ i = 0 then D.weight i else 0) * pairNorm u v +
      D.weight i / (2 * radius D x₀ i) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  by_cases hz : radius D x₀ i = 0
  · obtain ⟨hx, hy⟩ := radius_zero D x₀ i hz
    by_cases hij : D.page i = j <;>
      simp [hz, linearTerm, distance, hij, hx, hy, radius, add_sub_cancel_left]
  · dsimp [radius] at hz
    have hr : 0 < radius D x₀ i := lt_of_le_of_ne (radius_nonneg D x₀ i) (Ne.symm hz)
    by_cases hij : D.page i = j
    · have h := pairNorm_quadratic_upper (x₀ - D.spine i) u (-D.normal i) v
        (by simpa [radius] using hr)
      have hm := mul_le_mul_of_nonneg_left h (hw i)
      convert hm using 1 <;> simp [linearTerm, distance, hij, hz, radius, inner_neg_left,
        show x₀ + u - D.spine i = (x₀ - D.spine i) + u by abel,
        show v - D.normal i = -D.normal i + v by abel, mul_add,
        div_mul_eq_mul_div, mul_div_assoc, add_div, sub_div, neg_div, mul_neg, mul_comm, mul_left_comm, mul_assoc] <;> ring
    · have h := pairNorm_quadratic_upper (x₀ - D.spine i) u (‖D.normal i‖ : ℝ) (‖v‖ : ℝ)
        (by simpa [radius] using hr)
      have hm := mul_le_mul_of_nonneg_left h (hw i)
      convert hm using 1 <;> simp [linearTerm, distance, hij, hz, radius,
        show x₀ + u - D.spine i = (x₀ - D.spine i) + u by abel,
        mul_add, div_mul_eq_mul_div, mul_div_assoc, add_div, sub_div, neg_div, mul_neg, mul_comm, mul_left_comm, mul_assoc, add_comm, Real.inner_apply,
        Real.norm_eq_abs, abs_of_nonneg (norm_nonneg v)] <;> ring

theorem linearTerm_sum (D : Sample E V I K) (x₀ u : E) (j : K) (v : V) :
    (∑ i, linearTerm D x₀ j u v i) =
      ⟪tangent D x₀, u⟫_ℝ - ⟪pageVector D x₀ j, v⟫_ℝ +
        outsideMass D x₀ j * ‖v‖ := by
  have hp : ⟪pageVector D x₀ j, v⟫_ℝ =
      ∑ i, if D.page i = j then D.weight i / radius D x₀ i * ⟪D.normal i, v⟫_ℝ else 0 := by
    rw [pageVector, sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hij : D.page i = j <;> simp [hij, real_inner_smul_left]
  have hi : ∀ i, linearTerm D x₀ j u v i =
      D.weight i / radius D x₀ i * ⟪x₀ - D.spine i, u⟫_ℝ -
      (if D.page i = j then D.weight i / radius D x₀ i * ⟪D.normal i, v⟫_ℝ else 0) +
      (D.weight i / radius D x₀ i * ‖D.normal i‖ -
        (if D.page i = j then D.weight i / radius D x₀ i * ‖D.normal i‖ else 0)) * ‖v‖ := by
    intro i
    by_cases hij : D.page i = j <;> simp [linearTerm, hij] <;> ring
  simp_rw [hi]
  rw [hp]
  simp [tangent, outsideMass, totalMass, pageMass, sum_inner,
    real_inner_smul_left, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_mul, sub_mul]

theorem loss_lower (D : Sample E V I K) (hw : NonnegativeWeights D)
    (x₀ u : E) (j : K) (v : V) :
    spineLoss D x₀ + ⟪tangent D x₀, u⟫_ℝ - ⟪pageVector D x₀ j, v⟫_ℝ +
      outsideMass D x₀ j * ‖v‖ + atomMass D x₀ * pairNorm u v ≤
      loss D j (x₀ + u) v := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => point_lower D hw x₀ u j v i)
  simpa only [Finset.sum_add_distrib, ← Finset.sum_mul, linearTerm_sum,
    spineLoss, atomMass, loss, add_assoc, sub_eq_add_neg] using h

theorem loss_upper (D : Sample E V I K) (hw : NonnegativeWeights D)
    (x₀ u : E) (j : K) (v : V) :
    loss D j (x₀ + u) v ≤
      spineLoss D x₀ + ⟪tangent D x₀, u⟫_ℝ - ⟪pageVector D x₀ j, v⟫_ℝ +
      outsideMass D x₀ j * ‖v‖ + atomMass D x₀ * pairNorm u v +
      curvatureCharge D x₀ * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => point_upper D hw x₀ u j v i)
  simpa only [Finset.sum_add_distrib, ← Finset.sum_mul, linearTerm_sum,
    spineLoss, atomMass, curvatureCharge, loss, add_assoc, sub_eq_add_neg] using h

end BookMedian
end
