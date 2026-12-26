module
public import HitSpectrum.Product
@[expose] public noncomputable section
namespace HitSpectrum
open Finset Real Filter Topology
open scoped Classical Matrix

variable {S : Type} [Fintype S] [DecidableEq S] (B : Matrix S S ℝ) (c : ℝ)
  (positive : ∀ i j, 0 ≤ B i j) (gap : ∀ i, (∑ j, B i j) < c)

include positive gap in
theorem comparison (x y : S → ℝ)
    (le : operator B (fun _ => c) 0 *ᵥ x ≤ operator B (fun _ => c) 0 *ᵥ y) :
    x ≤ y := by
  intro i
  by_contra! bad
  obtain ⟨k,_,top⟩ := exists_max_image univ (fun j => x j - y j) ⟨i,mem_univ i⟩
  have hp := (sub_pos.mpr bad).trans_le (top i (mem_univ _))
  have step := le k
  simp only [operator,Matrix.sub_mulVec,Pi.sub_apply,Matrix.mulVec_diagonal,
    Pi.zero_apply,add_zero] at step
  have b : (B *ᵥ x) k - (B *ᵥ y) k ≤ (∑ j, B k j)*(x k - y k) := by
    simp only [Matrix.mulVec,dotProduct,← sum_sub_distrib,sum_mul,← mul_sub]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (top j (mem_univ _)) (positive k j)
  have u := mul_lt_mul_of_pos_right (gap k) hp
  linarith

include positive gap in
theorem nonsingular : IsUnit (operator B (fun _ => c) 0) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y eq
  exact le_antisymm (comparison B c positive gap x y eq.le)
    (comparison B c positive gap y x eq.ge)

include positive gap in
theorem branch (K : Matrix S S ℝ) (e : ℝ)
    (law : ∀ i j, c*K i j = (if i = j then e else 0) + ∑ l, B i l*K l j) :
    K = (operator B (fun _ => c) 0)⁻¹ * Matrix.diagonal (fun _ => e) := by
  have h : operator B (fun _ => c) 0 * K = Matrix.diagonal (fun _ => e) := by
    ext i j
    simp only [operator,Pi.zero_apply,add_zero,sub_mul,Matrix.sub_apply,
      Matrix.diagonal_mul,sub_eq_iff_eq_add,Matrix.diagonal_apply]
    exact law i j
  rw [← h,← mul_assoc,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (nonsingular B c positive gap)),one_mul]

include positive gap in
theorem mass (K : Matrix S S ℝ) (e b : ℝ) (row : ∀ i, (∑ j, B i j) = b) (strict : b < c)
    (law : ∀ i j, c*K i j = (if i = j then e else 0) + ∑ l, B i l*K l j) :
    ∀ i, (∑ j, K i j) = e/(c-b) := by
  have eq : operator B (fun _ => c) 0 *ᵥ (fun i => ∑ j, K i j) =
      operator B (fun _ => c) 0 *ᵥ (fun _ => e/(c-b)) := by
    funext i
    simp only [operator,Matrix.sub_mulVec,Pi.sub_apply,Matrix.mulVec_diagonal,
      Pi.zero_apply,add_zero]
    simp only [Matrix.mulVec,dotProduct]
    rw [mul_sum]
    simp only [law, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← sum_mul, row]
    rw [sum_comm]
    simp only [← mul_sum]
    have ht := div_mul_cancel₀ e (sub_pos.mpr strict).ne'
    linarith
  exact fun i => congrFun (le_antisymm (comparison B c positive gap _ _ eq.le)
    (comparison B c positive gap _ _ eq.ge)) i

end HitSpectrum
