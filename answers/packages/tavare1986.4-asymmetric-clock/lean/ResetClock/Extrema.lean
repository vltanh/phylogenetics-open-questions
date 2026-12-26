module
public import ResetClock.Fit
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ResetClock
open Finset
open scoped Classical

theorem total4 (u : Vec) : total u = u 0 + u 1 + u 2 + u 3 := by
  simp [total,Base,Fin.sum_univ_succ]
  ring

theorem dot4 (u : Vec) : dot u u = u 0^2 + u 1^2 + u 2^2 + u 3^2 := by
  simp [dot,Base,Fin.sum_univ_succ]
  ring

theorem smallest {u : Vec} {m t : ℝ} (non : 0 ≤ total u)
    (hm : 0 ≤ m) (ht : m ≤ t) (first : u 0 ≤ m)
    (eq : assocMass (lowerVec m t) ≤ assocMass u) :
    total (lowerVec m t) ≤ total u := by
  have h : dot (lowerVec m t) (lowerVec m t) + 2*t*(total u - total (lowerVec m t)) ≤
      dot u u := by
    rw [dot4,dot4,total4,total4]
    simp [lowerVec]
    nlinarith [sq_nonneg (u 0 - m),sq_nonneg (u 1 - t),sq_nonneg (u 2 - t),
      sq_nonneg (u 3 - t),mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr first)]
  have hl : 2*t ≤ total (lowerVec m t) := by
    rw [total4]
    simp [lowerVec]
    linarith
  unfold assocMass at eq
  by_contra! hh
  have aux : total u + total (lowerVec m t) - 2*t > 0 := by
    rw [total4 (lowerVec m t)] at *
    simp [lowerVec] at hh ⊢
    linarith
  nlinarith [mul_pos aux (sub_pos.mpr hh)]

theorem loss (u c : Vec) (cap : ∀ i, u i ≤ c i) (least : ∀ i, c 0 ≤ c i) :
    assocMass c - assocMass u ≤ 2*(total c - c 0)*(total c - total u) := by
  have hd (i) := sub_nonneg.mpr (cap i)
  have hm (i) := sub_nonneg.mpr (least i)
  unfold assocMass
  rw [dot4, dot4, total4, total4]
  linarith only [mul_nonneg (hd 0) (hd 1),mul_nonneg (hd 0) (hd 2),
    mul_nonneg (hd 0) (hd 3),mul_nonneg (hd 1) (hd 2),
    mul_nonneg (hd 1) (hd 3),mul_nonneg (hd 2) (hd 3),
    mul_nonneg (hm 1) (hd 1),mul_nonneg (hm 2) (hd 2),mul_nonneg (hm 3) (hd 3)]

theorem largest {u c : Vec} {z : ℝ} (cap : ∀ i, u i ≤ c i)
    (least : ∀ i, c 0 ≤ c i) (pos : c 0 < total c)
    (eq : assocMass (upperVec c z) ≥ assocMass u) :
    total u ≤ total (upperVec c z) := by
  have h := loss u c cap least
  have e : assocMass c - assocMass (upperVec c z) =
      2*(total c - c 0)*(total c - total (upperVec c z)) := by
    unfold assocMass
    rw [dot4,dot4,total4,total4]
    simp [upperVec]
    ring
  apply le_of_mul_le_mul_left _ (mul_pos (show (0:ℝ) < 2 by norm_num) (sub_pos.mpr pos))
  linarith

end ResetClock
