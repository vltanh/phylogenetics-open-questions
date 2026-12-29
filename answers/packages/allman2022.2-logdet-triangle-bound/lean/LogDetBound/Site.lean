module

public import LogDetBound.Clock
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section
namespace LogDetBound

noncomputable section

open Matrix
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem row_variance (p x : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i = 1) :
    (∑ i, p i * x i) ^ 2 ≤ ∑ i, p i * (x i ^ 2) := by
  let m := ∑ i, p i * x i
  have h : 0 ≤ ∑ i, p i * (x i - m) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have hexpand (i : ι) : p i * (x i - m) ^ 2 =
      p i * (x i ^ 2) - p i * x i * (2 * m) + p i * m ^ 2 := by ring
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h
  rw [← Finset.sum_mul, ← Finset.sum_mul, hm] at h
  unfold m at h
  linarith

omit [DecidableEq ι] in
theorem kernel_contraction (π x : ι → ℝ) (P : Mat ι)
    (hp : ∀ i, 0 < π i) (h : StationaryKernel π P) :
    weightedSquare π (P *ᵥ x) ≤ weightedSquare π x := by
  calc
    _ ≤ ∑ i, π i * ∑ j, P i j * (x j ^ 2) := by
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (row_variance (P i) x (h.nonneg i) (h.rows i)) (hp i).le
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, h.station]

theorem diagonal_square (π x : ι → ℝ) :
    bilinear (diagonal π) x x = weightedSquare π x := by
  unfold bilinear weightedSquare dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec_diagonal]
  ring

theorem pair_bilinear (R : Rate ι) (t : ℝ) (x y : ι → ℝ) :
    bilinear (pairSite R t) x y =
      bilinear (diagonal R.π) (transition R t *ᵥ x) (transition R t *ᵥ y) := by
  simp only [bilinear, pairSite, Matrix.mul_assoc, ← mulVec_mulVec,
    Matrix.dotProduct_transpose_mulVec]
  rw [dotProduct_comm]

theorem pair_square (R : Rate ι) (t : ℝ) (x : ι → ℝ) :
    bilinear (pairSite R t) x x = weightedSquare R.π (transition R t *ᵥ x) := by
  rw [pair_bilinear, diagonal_square]

theorem pair_monotone (R : Rate ι) (s t : ℝ) (hst : s ≤ t) (x : ι → ℝ) :
    bilinear (pairSite R t) x x ≤ bilinear (pairSite R s) x x := by
  rw [pair_square, pair_square, ← sub_add_cancel t s, transition_compose, ← mulVec_mulVec]
  exact kernel_contraction _ _ _ R.positive (transition_kernel R _ (sub_nonneg.mpr hst))

theorem pair_marginal_bound (R : Rate ι) (t : ℝ) (ht : 0 ≤ t) (x : ι → ℝ) :
    bilinear (pairSite R t) x x ≤ bilinear (diagonal R.π) x x := by
  simpa only [pairSite, transition_zero, transpose_one, Matrix.one_mul, Matrix.mul_one]
    using pair_monotone R 0 t ht x

theorem pair_strict (R : Rate ι) (t : ℝ) (x : ι → ℝ) (hx : x ≠ 0) :
    0 < bilinear (pairSite R t) x x := by
  have hn : transition R t *ᵥ x ≠ 0 := by
    intro h
    exact hx (Matrix.mulVec_injective_of_isUnit (transition_unit R t)
      (h.trans (Matrix.mulVec_zero _).symm))
  rw [pair_bilinear]
  simpa only [star_trivial, bilinear] using
    (Matrix.posDef_diagonal_iff.mpr R.positive).dotProduct_mulVec_pos hn

theorem pair_symmetric (R : Rate ι) (t : ℝ) : (pairSite R t)ᵀ = pairSite R t := by
  simp [pairSite, Matrix.mul_assoc]

theorem pair_positive (R : Rate ι) (t : ℝ) (ht : 0 < t) (i j : ι) :
    0 < pairSite R t i j := by
  unfold pairSite
  rw [Matrix.mul_apply]
  apply Finset.sum_pos _ ⟨i, Finset.mem_univ i⟩
  intro k _
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  exact mul_pos (mul_pos (transition_positive R t ht k i) (R.positive k))
    (transition_positive R t ht k j)

end

end LogDetBound
