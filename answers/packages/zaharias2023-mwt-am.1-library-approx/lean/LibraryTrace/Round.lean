module
public import LibraryTrace.Mass
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LibraryTrace
open Finset Filter
open scoped Classical

private lemma sum_bounds {k : ℕ} {width : Layout k} (a b : ℕ) (u v z : Weights width)
    (h : ∀ i j x y, a * u i j x y ≤ b * v i j x y ∧
      b * v i j x y ≤ a * (u i j x y + z i j x y)) :
    a * mass u ≤ b * mass v ∧ b * mass v ≤ a * (mass u + mass z) := by
  constructor
  · simp only [mass, mul_sum, mul_ite, mul_zero]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    split
    · exact sum_le_sum fun x _ => sum_le_sum fun y _ => (h i j x y).1
    · exact le_rfl
  · simp only [mass, ← sum_add_distrib, ite_add_ite, add_zero, mul_sum, mul_ite, mul_zero]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    split
    · exact sum_le_sum fun x _ => sum_le_sum fun y _ => (h i j x y).2
    · exact le_rfl

theorem scaled_bounds {k : ℕ} {width : Layout k} (w : Weights width) (R : ℕ) (hw : 0 < mass w) :
    mass (scaled w R) ≤ R ∧ R ≤ mass (scaled w R) + supportSize w ∧
    ∀ t : Trace width, mass w * score (scaled w R) t ≤ R * score w t ∧
      R * score w t ≤ mass w * (score (scaled w R) t + supportSize w) := by
  let z : Weights width := fun i j x y => if 0 < w i j x y then 1 else 0
  have bound (i j : Fin k) (x : Fin (width i)) (y : Fin (width j)) :
      mass w * scaled w R i j x y ≤ R * w i j x y ∧
      R * w i j x y ≤ mass w * (scaled w R i j x y + z i j x y) := by
    refine ⟨Nat.mul_div_le _ _, ?_⟩
    rcases Nat.eq_zero_or_pos (w i j x y) with hz|hp
    · simp [hz]
    · unfold z
      rw [ite_eq_left hp]
      exact (Nat.lt_mul_div_succ (R * w i j x y) hw).le
  have total := sum_bounds (mass w) R (scaled w R) w z bound
  rw [mul_comm R (mass w)] at total
  refine ⟨Nat.le_of_mul_le_mul_left total.1 hw, Nat.le_of_mul_le_mul_left total.2 hw, ?_⟩
  intro t
  let keep (v : Weights width) : Weights width := fun i j x y =>
    if t.column i x = t.column j y then v i j x y else 0
  apply sum_bounds (mass w) R (keep (scaled w R)) (keep w) z
  intro i j x y
  unfold keep
  split
  · exact bound i j x y
  · simp

end LibraryTrace
