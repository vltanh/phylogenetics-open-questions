import SpectralPartitions.RankTwo
import SpectralPartitions.Kernel

namespace SpectralPartitions
open scoped BigOperators

-- These finite calculations use rational orthonormal bases; no numerical
-- eigendecomposition or approximate sign decision enters the proof.
theorem star_orthonormal_V (j k : Fin 3) :
    (∑ i : Fin 4, V i j * V i k) = if j = k then 1 else 0 := by
  fin_cases j <;> fin_cases k <;> norm_num [V, Fin.sum_univ_succ]

theorem star_orthonormal_W (j k : Fin 3) :
    (∑ i : Fin 4, W i j * W i k) = if j = k then 1 else 0 := by
  fin_cases j <;> fin_cases k <;> norm_num [W, Fin.sum_univ_succ]

theorem star_projector_V (e f : Fin 4) : gram V e f = H e f := by
  fin_cases e <;> fin_cases f <;> norm_num [V, H, gram, Fin.sum_univ_succ]

theorem star_projector_W (e f : Fin 4) : gram W e f = H e f := by
  fin_cases e <;> fin_cases f <;> norm_num [W, H, gram, Fin.sum_univ_succ]

theorem star_centered_V (k : Fin 3) : (∑ e : Fin 4, V e k) = 0 := by
  fin_cases k <;> norm_num [V, Fin.sum_univ_succ]

theorem star_centered_W (k : Fin 3) : (∑ e : Fin 4, W e k) = 0 := by
  fin_cases k <;> norm_num [W, Fin.sum_univ_succ]

/-- All four read distributions are strictly positive, normalized, and share mean 1/4. -/
theorem star_probabilities_V (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/10) :
    (∀ i j, 0 < readProb V t i j) ∧
    (∀ i, ∑ j : Fin 4, readProb V t i j = 1) ∧
    (∀ j, readMean (readProb V t) j = 1/4) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [readProb, V, Fin.sum_univ_succ] <;> linarith
  constructor
  · intro i
    fin_cases i <;> norm_num [readProb, V, Fin.sum_univ_succ] <;> ring
  · intro j
    fin_cases j <;> norm_num [readMean, readProb, V, Fin.sum_univ_succ] <;> ring

theorem star_probabilities_W (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/10) :
    (∀ i j, 0 < readProb W t i j) ∧
    (∀ i, ∑ j : Fin 4, readProb W t i j = 1) ∧
    (∀ j, readMean (readProb W t) j = 1/4) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [readProb, W, Fin.sum_univ_succ] <;> linarith
  constructor
  · intro i
    fin_cases i <;> norm_num [readProb, W, Fin.sum_univ_succ] <;> ring
  · intro j
    fin_cases j <;> norm_num [readMean, readProb, W, Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 1850000 in
/-- The source's covariance is derived from the explicit read probabilities. -/
theorem star_covariance_V (t : ℝ) (e f : Fin 4) :
    covariance (readProb V t) e f =
      ∑ k : Fin 3, eigenvalue t k * V e k * V f k := by
  fin_cases e <;> fin_cases f <;>
    norm_num [covariance, readMean, readProb, eigenvalue, V, Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 1850000 in
theorem star_covariance_W (t : ℝ) (e f : Fin 4) :
    covariance (readProb W t) e f =
      ∑ k : Fin 3, eigenvalue t k * W e k * W f k := by
  fin_cases e <;> fin_cases f <;>
    norm_num [covariance, readMean, readProb, eigenvalue, W, Fin.sum_univ_succ] <;> ring

theorem star_eigen_V (t : ℝ) (e : Fin 4) (k : Fin 3) :
    (∑ f : Fin 4, covariance (readProb V t) e f * V f k) =
      eigenvalue t k * V e k := by
  simp_rw [star_covariance_V, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, star_orthonormal_V]
  simp

theorem star_eigen_W (t : ℝ) (e : Fin 4) (k : Fin 3) :
    (∑ f : Fin 4, covariance (readProb W t) e f * W f k) =
      eigenvalue t k * W e k := by
  simp_rw [star_covariance_W, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, star_orthonormal_W]
  simp

theorem star_simple_spectrum (t : ℝ) (ht : 0 < t) :
    0 < eigenvalue t 0 ∧ eigenvalue t 0 < eigenvalue t 1 ∧
      eigenvalue t 1 < eigenvalue t 2 := by
  norm_num [eigenvalue]
  constructor <;> nlinarith [sq_nonneg t]

/-- Both families converge to exactly the same strictly positive read data. -/
theorem star_same_limit (i j : Fin 4) :
    readProb V 0 i j = readProb W 0 i j := by
  fin_cases i <;> fin_cases j <;> norm_num [readProb, V, W, Fin.sum_univ_succ]

/-- Exact Lipschitz-in-t certificates suffice; no unformalized limit argument is needed. -/
theorem star_nearby_V (t : ℝ) (ht : 0 ≤ t) (i j : Fin 4) :
    |readProb V t i j - readProb V 0 i j| ≤ t := by
  fin_cases i <;> fin_cases j <;>
    norm_num [readProb, V, Fin.sum_univ_succ] <;>
    apply abs_le.mpr <;> constructor <;> linarith

theorem star_nearby_W (t : ℝ) (ht : 0 ≤ t) (i j : Fin 4) :
    |readProb W t i j - readProb W 0 i j| ≤ t := by
  fin_cases i <;> fin_cases j <;>
    norm_num [readProb, W, Fin.sum_univ_succ] <;>
    apply abs_le.mpr <;> constructor <;> linarith

/-- Every product is nonzero; the first basis gives one cell, the other two. -/
theorem star_products_V (i : Fin 4) : rowProduct V i = 1/8 := by
  fin_cases i <;> norm_num [rowProduct, V, Fin.prod_univ_succ]

theorem star_products_W :
    rowProduct W 0 = -43/25000 ∧ rowProduct W 1 = -1771/25000 ∧
    rowProduct W 2 = 2261/25000 ∧ rowProduct W 3 = 533/25000 := by
  norm_num [rowProduct, W, Fin.prod_univ_succ]

theorem star_partition_changes :
    SameSign (rowProduct V 0) (rowProduct V 2) ∧
    ¬SameSign (rowProduct W 0) (rowProduct W 2) := by
  norm_num [SameSign, rowProduct, V, W, Fin.prod_univ_succ]


/-- An arbitrary positive data tolerance admits two simple-spectrum datasets
    with the distinct, nodal-free partitions certified above. -/
theorem arbitrarily_close_examples (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1/10 ∧
      (∀ i j, |readProb V t i j - readProb W t i j| < ε) := by
  let t : ℝ := min (ε/4) (1/20)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have htε : t ≤ ε/4 := min_le_left _ _
  have htmax : t ≤ 1/20 := min_le_right _ _
  refine ⟨t, ht, by linarith, ?_⟩
  intro i j
  have h₁ := abs_le.mp (star_nearby_V t (le_of_lt ht) i j)
  have h₂ := abs_le.mp (star_nearby_W t (le_of_lt ht) i j)
  rw [← star_same_limit i j] at h₂
  have hbound : |readProb V t i j - readProb W t i j| ≤ 2*t := by
    apply abs_le.mpr
    constructor <;> linarith
  linarith

end SpectralPartitions
