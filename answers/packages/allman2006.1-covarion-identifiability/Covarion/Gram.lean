import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-! A block of the flattening across a false split, after removing nonzero
row and column scale factors. Columns are words with distinct exponential
nodes. Consecutive powers may start at one for an inactive class. -/
namespace Covarion
open scoped BigOperators

def weightedGram {I J : Type*} [Fintype I]
    (w : I → ℝ) (V : I → J → ℝ) (j k : J) : ℝ := ∑ i, w i * V i j * V i k

theorem gram_energy {I J : Type*} [Fintype I] [Fintype J]
    (w : I → ℝ) (V : I → J → ℝ) (v : J → ℝ) :
    (∑ j, v j * ∑ k, weightedGram w V j k * v k) =
      ∑ i, w i * (∑ j, V i j * v j)^2 := by
  classical
  simp only [weightedGram, pow_two, Finset.sum_mul, Finset.mul_sum]
  conv_lhs =>
    arg 2; ext j; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem gram_vandermonde_kernel {I : Type*} [Fintype I] {d : ℕ}
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (z : Fin d → ℝ)
    (hinj : Function.Injective z) (hz : ∀ j, z j ≠ 0) (power : I → ℕ)
    (offset : ℕ) (pivot : Fin d → I) (wp : ∀ j, 0 < w (pivot j))
    (pp : ∀ j, power (pivot j) = offset + j.val)
    (v : Fin d → ℝ)
    (kernel : ∀ j, ∑ k, weightedGram w (fun i l => z l ^ power i) j k * v k = 0) :
    v = 0 := by
  let V : I → Fin d → ℝ := fun i l => z l ^ power i
  have energy := gram_energy w V v
  have leftZero : (∑ j, v j * ∑ k, weightedGram w V j k * v k) = 0 := by
    simp [V, kernel]
  have each := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    mul_nonneg (hw i) (sq_nonneg (∑ j, V i j * v j)))).mp (energy.symm.trans leftZero)
  have van : (fun j => v j * z j ^ offset) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hinj
    intro k
    have e := each (pivot k) (Finset.mem_univ _)
    have m := (mul_eq_zero.mp e).resolve_left (wp k).ne'
    have b : (∑ j, V (pivot k) j * v j) = 0 := (sq_eq_zero_iff).mp m
    simpa only [V, pp, pow_add, mul_assoc, mul_left_comm, mul_comm] using b
  funext j
  have e : v j * z j ^ offset = 0 := congrFun van j
  exact (mul_eq_zero.mp e).resolve_right (pow_ne_zero _ (hz j))

end Covarion
