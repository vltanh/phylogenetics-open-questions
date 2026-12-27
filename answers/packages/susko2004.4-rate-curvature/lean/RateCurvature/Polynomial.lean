import RateCurvature.FiniteRates

namespace RateCurvature

noncomputable section

variable {ι : Type*} [Fintype ι]

theorem latticeMomentPolynomial_eval (w : ι → ℝ) (a δ : ℝ)
    (k : ι → ℕ) (j : ℕ) (x : ℝ) :
    (latticeMomentPolynomial w a δ k j).eval x =
      ∑ i, (w i * latticeRate a δ k i ^ j) * x ^ k i := by
  simp only [latticeMomentPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial]

theorem lattice_finiteMoment (w : ι → ℝ) (a δ : ℝ)
    (k : ι → ℕ) (j : ℕ) (t : ℝ) :
    finiteMoment w (latticeRate a δ k) j t =
      Real.exp (-a * t) * (latticeMomentPolynomial w a δ k j).eval
        (latticeCoordinate δ t) := by
  have he (i : ι) :
      Real.exp (-latticeRate a δ k i * t) =
        Real.exp (-a * t) * latticeCoordinate δ t ^ k i := by
    unfold latticeRate latticeCoordinate
    rw [show -(a + δ * (k i : ℝ)) * t =
      -a * t + (k i : ℝ) * (-δ * t) by ring]
    rw [Real.exp_add, Real.exp_natCast_mul]
  rw [latticeMomentPolynomial_eval, Finset.mul_sum]
  unfold finiteMoment
  apply Finset.sum_congr rfl
  intro i hi
  rw [he]
  ring

theorem lattice_curvature_numerator (w : ι → ℝ) (a δ β : ℝ)
    (k : ι → ℕ) (t : ℝ) :
    (β + 1) * finiteMoment w (latticeRate a δ k) 1 t ^ 2 -
        β * finiteMoment w (latticeRate a δ k) 0 t *
          finiteMoment w (latticeRate a δ k) 2 t =
      Real.exp (-a * t) ^ 2 *
        (latticeCurvaturePolynomial w a δ β k).eval (latticeCoordinate δ t) := by
  rw [lattice_finiteMoment w a δ k 0 t, lattice_finiteMoment w a δ k 1 t,
    lattice_finiteMoment w a δ k 2 t]
  simp only [latticeCurvaturePolynomial, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow]
  ring

theorem lattice_curvature {β : ℝ} (hβ : 0 < β) (w : ι → ℝ)
    (a δ : ℝ) (k : ι → ℕ) (j : ι) (hw : ∀ i, 0 < w i) (t : ℝ) :
    deriv (deriv (gammaDistance β (finiteMoment w (latticeRate a δ k) 0))) t =
      (Real.exp (-(Real.log (finiteMoment w (latticeRate a δ k) 0 t)) / β) /
        (β * finiteMoment w (latticeRate a δ k) 0 t ^ 2) *
        Real.exp (-a * t) ^ 2) *
          (latticeCurvaturePolynomial w a δ β k).eval (latticeCoordinate δ t) := by
  rw [finite_gamma_second_derivative (ne_of_gt hβ) w (latticeRate a δ k) j hw t]
  unfold gammaCurvature
  rw [lattice_curvature_numerator]
  ring

theorem lattice_curvature_signs {β : ℝ} (hβ : 0 < β) (w : ι → ℝ)
    (a δ : ℝ) (k : ι → ℕ) (j : ι) (hw : ∀ i, 0 < w i) (t : ℝ) :
    (deriv (deriv (gammaDistance β (finiteMoment w (latticeRate a δ k) 0))) t < 0 ↔
      (latticeCurvaturePolynomial w a δ β k).eval (latticeCoordinate δ t) < 0) ∧
    (deriv (deriv (gammaDistance β (finiteMoment w (latticeRate a δ k) 0))) t = 0 ↔
      (latticeCurvaturePolynomial w a δ β k).eval (latticeCoordinate δ t) = 0) ∧
    (0 < deriv (deriv (gammaDistance β (finiteMoment w (latticeRate a δ k) 0))) t ↔
      0 < (latticeCurvaturePolynomial w a δ β k).eval (latticeCoordinate δ t)) := by
  have hL := finiteLaplace_pos w (latticeRate a δ k) j hw t
  have hfactor : 0 <
      Real.exp (-(Real.log (finiteMoment w (latticeRate a δ k) 0 t)) / β) /
        (β * finiteMoment w (latticeRate a δ k) 0 t ^ 2) *
          Real.exp (-a * t) ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [lattice_curvature hβ w a δ k j hw t]
    exact positive_mul_negative_iff hfactor
  · rw [lattice_curvature hβ w a δ k j hw t]
    simp only [mul_eq_zero, ne_of_gt hfactor, false_or]
  · rw [lattice_curvature hβ w a δ k j hw t]
    exact mul_pos_iff_of_pos_left hfactor

theorem lattice_zero_polynomial {β : ℝ} (hβ : 0 < β) (w : ι → ℝ)
    (a δ : ℝ) (k : ι → ℕ) (j : ι) (hw : ∀ i, 0 < w i)
    (hzero : latticeCurvaturePolynomial w a δ β k = 0) (t : ℝ) :
    deriv (deriv (gammaDistance β (finiteMoment w (latticeRate a δ k) 0))) t = 0 := by
  rw [lattice_curvature hβ w a δ k j hw t, hzero, Polynomial.eval_zero, mul_zero]

theorem latticeCoordinate_injective {δ : ℝ} (hδ : δ ≠ 0) :
    Function.Injective (latticeCoordinate δ) := by
  intro x y h
  unfold latticeCoordinate at h
  exact mul_left_cancel₀ (neg_ne_zero.mpr hδ) (Real.exp_injective h)

theorem lattice_coordinate_at_time {δ x : ℝ} (hδ : δ ≠ 0) (hx : 0 < x) :
    latticeCoordinate δ (latticeTime δ x) = x := by
  unfold latticeCoordinate latticeTime
  rw [show -δ * (-Real.log x / δ) = Real.log x by field_simp [hδ] <;> ring]
  exact Real.exp_log hx

theorem lattice_time_at_coordinate {δ : ℝ} (hδ : δ ≠ 0) (t : ℝ) :
    latticeTime δ (latticeCoordinate δ t) = t := by
  unfold latticeTime latticeCoordinate
  rw [Real.log_exp]
  field_simp [hδ] <;> ring

theorem lattice_positive_time_domain {δ t : ℝ} (hδ : 0 < δ) :
    0 < latticeCoordinate δ t ∧ (latticeCoordinate δ t < 1 ↔ 0 < t) := by
  refine ⟨Real.exp_pos _, ?_⟩
  unfold latticeCoordinate
  rw [Real.exp_lt_one_iff]
  constructor
  · intro h
    rcases mul_neg_iff.mp h with hbad | hgood
    · exfalso
      linarith [hbad.1]
    · exact hgood.2
  · intro ht
    exact mul_neg_of_neg_of_pos (by linarith) ht

theorem lattice_root_time_iff {β δ x : ℝ} (hβ : 0 < β) (hδ : δ ≠ 0)
    (hx : 0 < x) (w : ι → ℝ) (a : ℝ) (k : ι → ℕ)
    (j : ι) (hw : ∀ i, 0 < w i) :
    deriv (deriv (gammaDistance β (finiteMoment w (latticeRate a δ k) 0)))
      (latticeTime δ x) = 0 ↔ (latticeCurvaturePolynomial w a δ β k).eval x = 0 := by
  have h := (lattice_curvature_signs hβ w a δ k j hw (latticeTime δ x)).2.1
  rwa [lattice_coordinate_at_time hδ hx] at h

theorem polynomial_exponential_zero_set_finite (B : Polynomial ℝ) (hB : B ≠ 0)
    {δ : ℝ} (hδ : δ ≠ 0) :
    Set.Finite {t : ℝ | B.eval (latticeCoordinate δ t) = 0} := by
  have hf := Polynomial.finite_setOfPred_isRoot hB
  change Set.Finite ((latticeCoordinate δ) ⁻¹' {x : ℝ | B.IsRoot x})
  exact hf.preimage (latticeCoordinate_injective hδ).injOn

theorem lattice_curvature_zero_set_finite {β δ : ℝ} (hβ : 0 < β) (hδ : δ ≠ 0)
    (w : ι → ℝ) (a : ℝ) (k : ι → ℕ) (j : ι) (hw : ∀ i, 0 < w i)
    (hB : latticeCurvaturePolynomial w a δ β k ≠ 0) :
    Set.Finite {t : ℝ |
      deriv (deriv (gammaDistance β (finiteMoment w (latticeRate a δ k) 0))) t = 0} := by
  have he : {t : ℝ |
      deriv (deriv (gammaDistance β (finiteMoment w (latticeRate a δ k) 0))) t = 0} =
      {t : ℝ | (latticeCurvaturePolynomial w a δ β k).eval (latticeCoordinate δ t) = 0} := by
    ext t
    exact (lattice_curvature_signs hβ w a δ k j hw t).2.1
  rw [he]
  exact polynomial_exponential_zero_set_finite _ hB hδ

theorem latticeMomentPolynomial_degree (w : ι → ℝ) (a δ : ℝ) (k : ι → ℕ)
    (j M : ℕ) (hk : ∀ i, k i ≤ M) :
    (latticeMomentPolynomial w a δ k j).natDegree ≤ M := by
  unfold latticeMomentPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le Finset.univ
  intro i hi
  exact (Polynomial.natDegree_monomial_le _).trans (hk i)

theorem latticeCurvaturePolynomial_degree (w : ι → ℝ) (a δ β : ℝ) (k : ι → ℕ)
    (M : ℕ) (hk : ∀ i, k i ≤ M) :
    (latticeCurvaturePolynomial w a δ β k).natDegree ≤ 2 * M := by
  have h₀ := latticeMomentPolynomial_degree w a δ k 0 M hk
  have h₁ := latticeMomentPolynomial_degree w a δ k 1 M hk
  have h₂ := latticeMomentPolynomial_degree w a δ k 2 M hk
  have hleft :
      (Polynomial.C (β + 1) * latticeMomentPolynomial w a δ k 1 ^ 2).natDegree ≤ 2 * M := by
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left 2 h₁))
  have hright :
      (Polynomial.C β * latticeMomentPolynomial w a δ k 0 *
        latticeMomentPolynomial w a δ k 2).natDegree ≤ 2 * M := by
    calc
      _ ≤ (Polynomial.C β * latticeMomentPolynomial w a δ k 0).natDegree +
          (latticeMomentPolynomial w a δ k 2).natDegree := Polynomial.natDegree_mul_le
      _ ≤ M + M := Nat.add_le_add ((Polynomial.natDegree_C_mul_le _ _).trans h₀) h₂
      _ = 2 * M := by omega
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le hleft hright)

theorem polynomial_exponential_zero_count (B : Polynomial ℝ) (hB : B ≠ 0)
    {δ : ℝ} (hδ : δ ≠ 0) (T : Finset ℝ)
    (hT : ∀ t ∈ T, B.eval (latticeCoordinate δ t) = 0) :
    T.card ≤ B.natDegree := by
  classical
  have hc := Finset.card_image_of_injective T (latticeCoordinate_injective hδ)
  rw [← hc]
  apply Polynomial.card_le_degree_of_subset_roots
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
  exact (Polynomial.mem_roots hB).2 (hT t ht)

theorem lattice_curvature_zero_count {β δ : ℝ} (hβ : 0 < β) (hδ : δ ≠ 0)
    (w : ι → ℝ) (a : ℝ) (k : ι → ℕ) (j : ι) (hw : ∀ i, 0 < w i)
    (hB : latticeCurvaturePolynomial w a δ β k ≠ 0) (T : Finset ℝ)
    (hT : ∀ t ∈ T,
      deriv (deriv (gammaDistance β (finiteMoment w (latticeRate a δ k) 0))) t = 0) :
    T.card ≤ (latticeCurvaturePolynomial w a δ β k).natDegree := by
  apply polynomial_exponential_zero_count _ hB hδ T
  intro t ht
  exact ((lattice_curvature_signs hβ w a δ k j hw t).2.1).mp (hT t ht)

end
end RateCurvature
