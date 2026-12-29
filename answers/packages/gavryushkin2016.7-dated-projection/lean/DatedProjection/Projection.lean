import DatedProjection.Defs

open scoped BigOperators
noncomputable section

namespace DatedProjection

theorem scalar_projection_pythagoras (a c z : ℝ) (hz : c ≤ z) :
    (max a c-a)^2 + (z-max a c)^2 ≤ (z-a)^2 := by
  rcases le_total c a with hca | hac
  · simp [max_eq_left hca]
  · rw [max_eq_right hac]
    nlinarith [mul_nonneg (sub_nonneg.mpr hac) (sub_nonneg.mpr hz)]

theorem positive_quadratic_diagonal {d : ℕ} (A : Mat d)
    (hA : ∀ v : Fin d → ℝ, 0 ≤ ∑ i, ∑ j, v i * A i j * v j) :
    ∀ i, 0 ≤ A i i := by
  classical
  intro i
  have h := hA (fun j => if j = i then 1 else 0)
  simpa using h

theorem integrated_diagonal_order {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (p q : Ω → ℝ) (H : ℝ)
    (hp : MeasureTheory.Integrable p μ) (hq : MeasureTheory.Integrable q μ)
    (hpq : ∀ ω, p ω ≤ q ω) :
    H-(∫ ω, q ω ∂μ) ≤ H-(∫ ω, p ω ∂μ) := by
  have h := MeasureTheory.integral_mono hp hq hpq
  linarith

theorem matrixSq_nonnegative {d : ℕ} (A : Mat d) : 0 ≤ matrixSq A := by
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

theorem matrix_diagonal_sq {d : ℕ} (a : Fin d → ℝ) :
    matrixSq (Matrix.diagonal a) = vecSq a := by
  classical
  simp [matrixSq, vecSq, Matrix.diagonal_apply]

theorem diagonal_sub {d : ℕ} (a b : Fin d → ℝ) :
    Matrix.diagonal a - Matrix.diagonal b = Matrix.diagonal (fun i => a i-b i) := by
  classical
  ext i j
  by_cases hij : i = j <;> simp [Matrix.diagonal_apply, hij]

theorem matrix_projection_pythagoras {d : ℕ} (a c : Fin d → ℝ) (B : Mat d)
    (hB : ∀ i, c i ≤ B i i) :
    vecSq (fun i => clamp a c i-a i) + matrixSq (B-Matrix.diagonal (clamp a c)) ≤
      matrixSq (B-Matrix.diagonal a) := by
  classical
  have h : matrixSq (Matrix.diagonal (clamp a c)-Matrix.diagonal a) +
      matrixSq (B-Matrix.diagonal (clamp a c)) ≤ matrixSq (B-Matrix.diagonal a) := by
    unfold matrixSq
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    by_cases hij : i = j
    · subst j
      simpa [Matrix.diagonal_apply, clamp] using scalar_projection_pythagoras (a i) (c i) (B i i) (hB i)
    · simp [Matrix.diagonal_apply, hij]
  simpa only [diagonal_sub, matrix_diagonal_sq] using h

theorem matrix_eq_of_sq_sub_zero {d : ℕ} (A B : Mat d)
    (hzero : matrixSq (A-B) = 0) : A = B := by
  classical
  ext i j
  have hj : ((A-B) i j)^2 ≤ ∑ k, ((A-B) i k)^2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  have hi : (∑ k, ((A-B) i k)^2) ≤ matrixSq (A-B) := by
    exact Finset.single_le_sum
      (fun k _ => Finset.sum_nonneg fun t _ => sq_nonneg _) (Finset.mem_univ i)
  have hs : (A i j-B i j)^2 ≤ 0 := by
    simpa only [Matrix.sub_apply, hzero] using le_trans hj hi
  nlinarith [sq_nonneg (A i j-B i j)]

/-- The geometric inputs are precisely the spectral chord lower bound,
apartment attainment, and feasible diagonal inequalities proved in the paper. -/
theorem spectral_projection_certificate {X : Type*} [MetricSpace X] {d : ℕ}
    (F : X → Mat d) (x r : X) (a c : Fin d → ℝ) (S : Set X)
    (hx : F x = Matrix.diagonal a)
    (hr : F r = Matrix.diagonal (clamp a c))
    (hcal : ∀ u, matrixSq (F u-F x) ≤ (dist x u)^2)
    (hfeasible : ∀ u ∈ S, ∀ i, c i ≤ F u i i)
    (hattain : (dist x r)^2 = vecSq (fun i => clamp a c i-a i)) :
    ∀ u ∈ S, (dist x r)^2 + matrixSq (F u-F r) ≤ (dist x u)^2 := by
  intro u hu
  rw [hattain, hr]
  calc
    vecSq (fun i => clamp a c i-a i) + matrixSq (F u-Matrix.diagonal (clamp a c))
        ≤ matrixSq (F u-Matrix.diagonal a) := matrix_projection_pythagoras a c (F u) (hfeasible u hu)
    _ ≤ (dist x u)^2 := by simpa only [hx] using hcal u

theorem spectral_unique_nearest {X : Type*} [MetricSpace X] {d : ℕ}
    (F : X → Mat d) (hF : Function.Injective F) (x r : X) (S : Set X)
    (hr : r ∈ S)
    (hcert : ∀ u ∈ S, (dist x r)^2 + matrixSq (F u-F r) ≤ (dist x u)^2) :
    (∀ u ∈ S, dist x r ≤ dist x u) ∧
      (∀ u ∈ S, dist x u ≤ dist x r → u = r) := by
  constructor
  · intro u hu
    have hc := hcert u hu
    have hn := matrixSq_nonnegative (F u-F r)
    nlinarith [show 0 ≤ dist x r from dist_nonneg, show 0 ≤ dist x u from dist_nonneg]
  · intro u hu hd
    have hc := hcert u hu
    have hn := matrixSq_nonnegative (F u-F r)
    have he : matrixSq (F u-F r) = 0 := by
      nlinarith [show 0 ≤ dist x r from dist_nonneg, show 0 ≤ dist x u from dist_nonneg]
    exact hF (matrix_eq_of_sq_sub_zero (F u) (F r) he)

end DatedProjection
