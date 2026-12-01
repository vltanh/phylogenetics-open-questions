import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-! Algebra of the two recovered hidden endpoints. -/
namespace Covarion

open Matrix
open scoped BigOperators

/-- Given right inverses of the two conditional pattern matrices, the observed
two-block table determines the hidden joint matrix. -/
theorem recover_hidden_joint {H A B : Type*} [Fintype H] [DecidableEq H]
    [Fintype A] [Fintype B] (U : Matrix H A ℝ) (V : Matrix H B ℝ)
    (L : Matrix A H ℝ) (K : Matrix B H ℝ) (J : Matrix H H ℝ)
    (leftInv : U * L = 1) (rightInv : V * K = 1) :
    L.transpose * (U.transpose * J * V) * K = J := by
  have l : L.transpose * U.transpose = 1 := by
    rw [← Matrix.transpose_mul, leftInv, Matrix.transpose_one]
  calc
    _ = (L.transpose * U.transpose) * J * (V * K) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [l, rightInv, Matrix.one_mul, Matrix.mul_one]

/-- A symmetric positive definite joint table satisfies the strict pairwise
gap below (test the quadratic form at e_i - e_j). The trace matching is
unique even when stationary weights tie. -/
theorem strict_trace_matching {H : Type*} [Fintype H] (K : Matrix H H ℝ)
    (gap : ∀ i j, i ≠ j → 2 * K i j < K i i + K j j)
    (p : H ≃ H) (moved : ∃ i, p i ≠ i) :
    (∑ i, K i (p i)) < ∑ i, K i i := by
  classical
  have h (i : H) : 2 * K i (p i) ≤ K i i + K (p i) (p i) := by
    by_cases he : i = p i
    · conv_lhs => rw [← he]
      rw [← he]
      linarith
    · exact (gap i _ he).le
  obtain ⟨i, hi⟩ := moved
  have sumlt := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => h j)
    ⟨i, Finset.mem_univ _, gap i _ hi.symm⟩
  rw [← Finset.mul_sum, Finset.sum_add_distrib, p.sum_comp (fun j => K j j)] at sumlt
  linarith

end Covarion
