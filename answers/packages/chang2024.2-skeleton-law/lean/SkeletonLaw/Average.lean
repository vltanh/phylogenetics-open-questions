module
public import SkeletonLaw.Block
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SkeletonLaw
open Finset Real Filter Topology
open scoped Classical

theorem deviation {I : Type*} (s : Finset I) (p f g h : I → ℝ)
    (pos : ∀ i ∈ s, 0 ≤ p i) (gap : ∀ i ∈ s, |f i - g i| ≤ h i) :
    |mass s p f - mass s p g| ≤ mass s p h := by
  unfold mass
  rw [← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro i hi
  rw [← mul_sub,abs_mul,abs_of_nonneg (pos i hi)]
  exact mul_le_mul_of_nonneg_left (gap i hi) (pos i hi)

theorem swap {I J : Type*} (s : Finset I) (q : Finset J) (p : I → ℝ) (f : J → I → ℝ) :
    mass s p (fun i => ∑ j ∈ q, f j i) = ∑ j ∈ q, mass s p (f j) := by
  simp only [mass,mul_sum]
  rw [sum_comm]

theorem lin {I J : Type*} (s : Finset I) (q : Finset J) (p : I → ℝ) (f : J → I → ℝ)
    (w : J → ℝ) (norm : ∑ i ∈ s, p i = 1) :
    mass s p (fun i => 1 - ∑ j ∈ q, w j * f j i) =
      1 - ∑ j ∈ q, w j * mass s p (f j) := by
  unfold mass
  simp only [mul_sub,mul_one,sum_sub_distrib,norm]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem blockMean {I J : Type*} [DecidableEq J] (s : Finset I) (q : Finset J)
    (p : I → ℝ) (a : I → Finset J) (u : I → ℝ) (w b : J → ℝ) (e d : ℝ)
    (pos : ∀ i ∈ s, 0 ≤ p i) (norm : ∑ i ∈ s, p i = 1) (hd : 0 ≤ d)
    (sub : ∀ i ∈ s, a i ⊆ q) (hw : ∀ j ∈ q, 0 ≤ w j ∧ w j ≤ 1)
    (hu : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1) (empty : ∀ i ∈ s, a i = ∅ → u i = 1)
    (one : ∀ i ∈ s, ∀ j, a i = {j} → u i = 1 - w j)
    (single : ∀ j ∈ q, |mass s p (fun i => hit (a i) j) - b j| ≤ e)
    (pair : ∀ j ∈ q, ∀ k ∈ q.erase j,
      mass s p (fun i => hit (a i) j * hit (a i) k) ≤ d) :
    |mass s p u - (1 - ∑ j ∈ q, w j * b j)| ≤ q.card * e + q.card^2 * d := by
  let g j i := hit (a i) j
  have h := deviation s p u (fun i => 1 - ∑ j ∈ q, w j * hit (a i) j)
    (fun i => ∑ j ∈ q, ∑ k ∈ q.erase j, hit (a i) j * hit (a i) k) pos
    (fun i hi => point q (a i) (sub i hi) w (u i) hw (hu i hi) (empty i hi) (one i hi))
  rw [lin s q p g w norm, swap] at h
  have h₂ : (∑ j ∈ q, mass s p (fun i => ∑ k ∈ q.erase j, hit (a i) j * hit (a i) k)) ≤
      (q.card:ℝ)^2 * d := by
    rw [sq,mul_assoc,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro j hj
    rw [swap]
    have t := sum_le_sum (pair j hj)
    rw [sum_const,nsmul_eq_mul] at t
    exact t.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (erase_subset j q))) hd)
  have h₁ : |(1 - ∑ j ∈ q, w j * mass s p (g j)) - (1 - ∑ j ∈ q, w j * b j)| ≤
      q.card * e := by
    rw [sub_sub_sub_cancel_left,abs_sub_comm,← sum_sub_distrib,← nsmul_eq_mul,← sum_const]
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply sum_le_sum
    intro j hj
    rw [← mul_sub,abs_mul,abs_of_nonneg (hw j hj).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hw j hj).2).trans (single j hj)
  rw [add_comm]
  exact (abs_sub_le _ _ _).trans (add_le_add (h.trans h₂) h₁)

end SkeletonLaw
