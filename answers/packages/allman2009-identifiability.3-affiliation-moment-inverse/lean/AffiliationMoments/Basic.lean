import AffiliationMoments.Defs

namespace AffiliationMoments
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Summing a leaf of the actual affiliation kernel. -/
theorem degree_eq (p : ι → ℝ) (b δ : ℝ) (hp : ∑ i, p i = 1) (i : ι) :
    degree p b δ i = b + δ * p i := by
  simp only [degree, conn, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hp]
  simp [mul_ite, mul_comm]

/-- A diagonal-plus-constant kernel has an explicit bilinear sum. -/
theorem sum_conn (f g : ι → ℝ) (b δ : ℝ) :
    (∑ i, ∑ j, f i * g j * conn b δ i j) =
      b * (∑ i, f i) * (∑ j, g j) + δ * ∑ i, f i * g i := by
  classical
  calc
    (∑ i, ∑ j, f i * g j * conn b δ i j) =
        ∑ i, (f i * b * (∑ j, g j) + f i * g i * δ) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [conn, mul_add, Finset.sum_add_distrib]
      have h : (∑ j, f i * g j * b) = f i * b * (∑ j, g j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      rw [h]
      simp [mul_ite]
    _ = b * (∑ i, f i) * (∑ j, g j) + δ * ∑ i, f i * g i := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
      ring

/-- The path moment separates its constant and diagonal kernel terms. -/
theorem path3_eq (p : ι → ℝ) (b δ : ℝ) :
    path3 p b δ = b * (star p b δ 1) ^ 2 +
      δ * ∑ i, p i ^ 2 * degree p b δ i ^ 2 := by
  calc
    path3 p b δ = ∑ i, ∑ j,
        (p i * degree p b δ i) * (p j * degree p b δ j) * conn b δ i j := by
      unfold path3
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = b * (star p b δ 1) ^ 2 + δ * ∑ i, p i ^ 2 * degree p b δ i ^ 2 := by
      rw [sum_conn]
      simp only [star, pow_one]
      congr 1
      · ring
      · congr 1
        apply Finset.sum_congr rfl
        intro i hi
        ring

/-- The new four-vertex contrast is exactly beta times the degree variance. -/
theorem four_vertex_contrast (p : ι → ℝ) (b δ : ℝ) (hp : ∑ i, p i = 1) :
    star p b δ 3 - path3 p b δ = b * degreeVariance p b δ := by
  have hstar : star p b δ 3 = b * star p b δ 2 +
      δ * ∑ i, p i ^ 2 * degree p b δ i ^ 2 := by
    simp only [star, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [degree_eq p b δ hp i]
    ring
  rw [hstar, path3_eq]
  unfold degreeVariance
  ring

/-- The usual variance identity, derived only from the finite normalized weights. -/
theorem degreeVariance_eq (p : ι → ℝ) (b δ : ℝ) (hp : ∑ i, p i = 1) :
    degreeVariance p b δ =
      ∑ i, p i * (degree p b δ i - star p b δ 1) ^ 2 := by
  let m := star p b δ 1
  have h : (∑ i, p i * (degree p b δ i - m) ^ 2) =
      star p b δ 2 - 2 * m * star p b δ 1 + m ^ 2 * (∑ i, p i) := by
    simp only [star, pow_one, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hp] at h
  unfold degreeVariance
  dsimp [m] at h ⊢
  nlinarith [h]

/-- Every positive nonuniform mass vector has strictly positive degree variance. -/
theorem variance_pos_of_nonuniform (p : ι → ℝ) (b δ : ℝ)
    (hp : ∑ i, p i = 1) (hpos : ∀ i, 0 < p i) (hδ : δ ≠ 0)
    (hnon : ¬ Uniform p) : 0 < degreeVariance p b δ := by
  classical
  obtain ⟨i, j, hij⟩ : ∃ i j, p i ≠ p j := by
    simpa only [Uniform, not_forall] using hnon
  have hd : degree p b δ i ≠ degree p b δ j := by
    rw [degree_eq p b δ hp i, degree_eq p b δ hp j]
    intro h
    apply hij
    apply mul_left_cancel₀ hδ
    linarith
  have hex : ∃ k, degree p b δ k ≠ star p b δ 1 := by
    by_cases hi : degree p b δ i = star p b δ 1
    · exact ⟨j, fun hj => hd (hi.trans hj.symm)⟩
    · exact ⟨i, hi⟩
  rw [degreeVariance_eq p b δ hp]
  apply Finset.sum_pos'
  · intro k hk
    exact mul_nonneg (le_of_lt (hpos k)) (sq_nonneg _)
  · obtain ⟨k, hk⟩ := hex
    exact ⟨k, Finset.mem_univ k, mul_pos (hpos k) (sq_pos_of_ne_zero (sub_ne_zero.mpr hk))⟩

/-- Explicit inversion on the entire nonuniform locus, including repeated masses. -/
theorem nonuniform_beta_inverse (p : ι → ℝ) (b δ : ℝ)
    (hp : ∑ i, p i = 1) (hpos : ∀ i, 0 < p i) (hδ : δ ≠ 0)
    (hnon : ¬ Uniform p) : nonuniformBeta p b δ = b := by
  unfold nonuniformBeta
  rw [four_vertex_contrast p b δ hp]
  exact mul_div_cancel_right₀ b (ne_of_gt (variance_pos_of_nonuniform p b δ hp hpos hδ hnon))

/-- Centering at beta leaves only the all-equal latent-label term of a wedge. -/
theorem centered_wedge_beta (p : ι → ℝ) (b δ : ℝ) :
    centeredWedge p b δ b = δ ^ 2 * powerSum p 3 := by
  classical
  have ht : ∀ i j k, p i * p j * p k *
      (conn b δ i j - b) * (conn b δ i k - b) =
      if j = i then (if k = i then δ ^ 2 * p i ^ 3 else 0) else 0 := by
    intro i j k
    by_cases hji : j = i
    · subst j
      by_cases hki : k = i
      · subst k
        simp only [conn, if_pos rfl]
        ring
      · simp [conn, hki, Ne.symm hki]
    · simp [conn, hji, Ne.symm hji]
  unfold centeredWedge
  simp_rw [ht]
  simp [powerSum, Finset.mul_sum]

/-- The beta-centered triangle has the same mass factor and one extra delta. -/
theorem centered_triangle_beta (p : ι → ℝ) (b δ : ℝ) :
    centeredTriangle p b δ b = δ ^ 3 * powerSum p 3 := by
  classical
  have ht : ∀ i j k, p i * p j * p k *
      (conn b δ i j - b) * (conn b δ j k - b) * (conn b δ k i - b) =
      if j = i then (if k = i then δ ^ 3 * p i ^ 3 else 0) else 0 := by
    intro i j k
    by_cases hji : j = i
    · subst j
      by_cases hki : k = i
      · subst k
        simp only [conn, if_pos rfl]
        ring
      · simp [conn, hki, Ne.symm hki]
    · simp [conn, hji, Ne.symm hji]
  unfold centeredTriangle
  simp_rw [ht]
  simp [powerSum, Finset.mul_sum]

theorem powerSum_three_pos [Nonempty ι] (p : ι → ℝ) (hpos : ∀ i, 0 < p i) :
    0 < powerSum p 3 := by
  unfold powerSum
  apply Finset.sum_pos'
  · intro i hi
    exact le_of_lt (pow_pos (hpos i) 3)
  · exact ⟨Classical.choice inferInstance, Finset.mem_univ _, pow_pos (hpos _) 3⟩

/-- The second denominator is positive, even in disassortative models. -/
theorem centered_wedge_pos [Nonempty ι] (p : ι → ℝ) (b δ : ℝ)
    (hpos : ∀ i, 0 < p i) (hδ : δ ≠ 0) : 0 < centeredWedge p b δ b := by
  rw [centered_wedge_beta]
  exact mul_pos (sq_pos_of_ne_zero hδ) (powerSum_three_pos p hpos)

/-- Once beta is recovered, a triangle and wedge recover alpha minus beta. -/
theorem delta_inverse [Nonempty ι] (p : ι → ℝ) (b δ : ℝ)
    (hpos : ∀ i, 0 < p i) (hδ : δ ≠ 0) : recoverDelta p b δ b = δ := by
  unfold recoverDelta
  rw [centered_triangle_beta, centered_wedge_beta]
  have hs : powerSum p 3 ≠ 0 := ne_of_gt (powerSum_three_pos p hpos)
  field_simp [hδ, hs]
  <;> ring

/-- All centered stars give the ordinary power sums of the group proportions. -/
theorem centered_star_beta (p : ι → ℝ) (b δ : ℝ) (k : ℕ) :
    centeredStar p b δ b k = δ ^ k * powerSum p (k + 1) := by
  classical
  have hleaf : ∀ i, (∑ j, p j * (conn b δ i j - b)) = δ * p i := by
    intro i
    simp [conn, mul_ite, mul_comm]
  unfold centeredStar
  simp_rw [hleaf]
  rw [powerSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_pow, pow_succ]
  ring

end AffiliationMoments
