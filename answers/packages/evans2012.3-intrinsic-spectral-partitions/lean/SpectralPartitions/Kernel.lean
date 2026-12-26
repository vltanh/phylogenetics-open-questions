import SpectralPartitions.Defs

namespace SpectralPartitions
open scoped BigOperators

/-- Every orthogonal coordinate change preserves the retained spectral kernel. -/
theorem gram_rotate {E K : Type*} [Fintype K] [DecidableEq K]
    (B : E → K → ℝ) (R : K → K → ℝ) (hR : OrthogonalRows R) :
    ∀ e f, gram (rotate B R) e f = gram B e f := by
  let A : Matrix E K ℝ := B
  let U : Matrix K K ℝ := R
  have hmat : U * U.transpose = 1 := by
    ext i j
    exact hR i j
  have h : (A * U) * (A * U).transpose = A * A.transpose := by
    calc
      (A * U) * (A * U).transpose = (A * U) * (U.transpose * A.transpose) := by
        rw [Matrix.transpose_mul]
      _ = A * ((U * U.transpose) * A.transpose) := by
        simp only [Matrix.mul_assoc]
      _ = A * A.transpose := by rw [hmat, Matrix.one_mul]
  intro e f
  simpa only [gram, rotate, Matrix.mul_apply, Matrix.transpose_apply] using! congrFun (congrFun h e) f

/-- Squared feature distance is computed directly from the projector kernel. -/
theorem distanceSq_gram {E K : Type*} [Fintype K]
    (B : E → K → ℝ) (e f : E) :
    distanceSq B e f = kernelDistance (gram B) e f := by
  unfold distanceSq kernelDistance gram
  calc
    (∑ k, (B e k - B f k)^2) =
        ∑ k, (B e k * B e k + B f k * B f k - 2*(B e k * B f k)) := by
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

/-- Kernel zero-distance classes retain precisely the information in the eigenspace. -/
theorem distanceSq_zero_iff {E K : Type*} [Fintype K]
    (B : E → K → ℝ) (e f : E) :
    distanceSq B e f = 0 ↔ B e = B f := by
  classical
  unfold distanceSq
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (B e k - B f k))]
  constructor
  · intro h
    funext k
    have hk := h k (Finset.mem_univ k)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hk)
  · intro h k hk
    rw [h]
    simp

/-- Equality classes are the coarsest classes preserving every retained linear statistic. -/
theorem all_linear_statistics_iff {E K : Type*} [Fintype K] [DecidableEq K]
    (B : E → K → ℝ) (e f : E) :
    (∀ a : K → ℝ, ∑ k, a k * B e k = ∑ k, a k * B f k) ↔ B e = B f := by
  constructor
  · intro h
    funext j
    have := h (fun k => if k = j then 1 else 0)
    simpa using this
  · intro h a
    rw [h]

/-- Entrywise kernel error delta gives the explicit four-delta distance certificate. -/
theorem kernel_error_bound {E : Type*} (P Q : E → E → ℝ)
    (δ : ℝ) (hδ : 0 ≤ δ) (h : ∀ e f, |P e f - Q e f| ≤ δ) (e f : E) :
    |kernelDistance P e f - kernelDistance Q e f| ≤ 4*δ := by
  have h₁ := abs_le.mp (h e e)
  have h₂ := abs_le.mp (h f f)
  have h₃ := abs_le.mp (h e f)
  unfold kernelDistance
  apply abs_le.mpr
  constructor <;> linarith

/-- A strict margin certifies an unchanged threshold graph, hence its components. -/
theorem threshold_stability (d d' τ δ : ℝ) (hδ : 0 ≤ δ)
    (herr : |d-d'| ≤ 4*δ)
    (hgap : d+4*δ < τ ∨ τ+4*δ < d) :
    (d < τ ↔ d' < τ) := by
  have hb := abs_le.mp herr
  rcases hgap with hgap | hgap
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

end SpectralPartitions
