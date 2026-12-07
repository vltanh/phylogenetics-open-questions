module
public import Centrality.Defs
@[expose] public section

namespace Centrality

open scoped BigOperators

/-- Componentwise bounds from a positive test vector enclose the eigenvalue of a
    positive eigenvector of a symmetric matrix. -/
theorem positive_eigenvalue_bounds {ι : Type} [Fintype ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (symmetric : ∀ i j, A i j = A j i) (x z : ι → ℝ)
    (lam lo hi : ℝ) (hx : ∀ i, 0 < x i) (hz : ∀ i, 0 < z i)
    (eigen : ∀ i, ∑ j, A i j * x j = lam * x i)
    (lower : ∀ i, lo * z i ≤ ∑ j, A i j * z j)
    (upper : ∀ i, (∑ j, A i j * z j) ≤ hi * z i) : lo ≤ lam ∧ lam ≤ hi := by
  let S := ∑ i, x i * z i
  have hS : 0 < S := Finset.sum_pos (fun i _ => mul_pos (hx i) (hz i)) Finset.univ_nonempty
  have transport : (∑ i, x i * ∑ j, A i j * z j) = lam * S := by
    calc
      _ = ∑ i, ∑ j, x i * (A i j * z j) := by simp only [Finset.mul_sum]
      _ = ∑ j, ∑ i, x i * (A i j * z j) := Finset.sum_comm
      _ = ∑ j, z j * ∑ i, A j i * x i := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        rw [symmetric i j]
        ring
      _ = lam * S := by
        simp only [eigen, S, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
  have factor (a : ℝ) : (∑ i, x i * (a * z i)) = a * S := by
    simp only [S, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hLower : (∑ i, x i * (lo * z i)) ≤ ∑ i, x i * ∑ j, A i j * z j :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (lower i) (hx i).le
  have hUpper : (∑ i, x i * ∑ j, A i j * z j) ≤ ∑ i, x i * (hi * z i) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (upper i) (hx i).le
  rw [factor, transport] at hLower
  rw [factor, transport] at hUpper
  exact ⟨(mul_le_mul_iff_of_pos_right hS).mp hLower,
    (mul_le_mul_iff_of_pos_right hS).mp hUpper⟩

end Centrality
