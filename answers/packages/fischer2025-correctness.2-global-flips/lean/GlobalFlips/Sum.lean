module
public import GlobalFlips.Flow
import Mathlib.Tactic
@[expose] public noncomputable section
namespace GlobalFlips
open Finset
open scoped Classical

variable {X : Type*} [Fintype X] {n : ℕ} {F : Fin n → Equiv.Perm X} {t s : X → ℤ}

theorem transport (I : ∀ i x, F i (F i x) = x) (U D C : X → X → ℤ)
    (bound : ∀ x i, U x (F i x) ≤ D (F i x) x + (C (F i x) x - C x (F i x))) :
    ∑ x, ∑ i, U x (F i x) ≤ ∑ x, ∑ i, D x (F i x) := by
  have rev (A : X → X → ℤ) :
      ∑ x, ∑ i, A (F i x) x = ∑ x, ∑ i, A x (F i x) := by
    rw [sum_comm, sum_comm (f := fun x i => A x (F i x))]
    refine sum_congr rfl fun i _ => ?_
    simpa only [I] using Equiv.sum_comp (F i) (fun x => A x (F i x))
  have h := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun i _ => bound x i
  simp only [sum_add_distrib, sum_sub_distrib, rev D, rev C, sub_self, add_zero] at h
  exact h

theorem recurrence (H : Pair F t s) (j : ℤ) (hj : 1 ≤ j) :
    3 * ((n : ℤ) - 4 * j - 4) * mass t s j ≤
      6 * (j+1) * mass t s (j+1) + 2 * (j+2) * mass t s (j-1) := by
  let D (x y : X) := (if t y - t x = -1 then gain t s (j+1) x else 0) +
    reversal t s j x y
  let C (x y : X) := if t x = t y then gain t s j x else 0
  have h := transport H.inv (upstream t s j) D C (by
    intro x i
    apply (localFlow H.left H.right j x i).trans
    dsimp [D, C]
    by_cases z : t x = t (F i x)
    · simp [z]
    · simp [z, Ne.symm z])
  have lo := sum_le_sum (s := univ) fun x _ => lower H.left H.right j x
  rw [← mul_sum] at lo
  have hi (x : X) : 3 * ∑ i, D x (F i x) ≤
      6 * (j+1) * gain t s (j+1) x + 2 * (j+2) * gain t s (j-1) x := by
    have b : (∑ i, if t (F i x) - t x = -1 then gain t s (j+1) x else 0) =
        falls F t x * gain t s (j+1) x := by
      unfold falls
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      unfold change
      split <;> simp
    dsimp only [D]
    rw [sum_add_distrib, b, mul_add]
    refine add_le_add ?_ (reverseCost H.right j hj x)
    unfold gain
    split
    · have p := H.left.cap x
      have q : falls F t x ≤ 2 * (j+1) := by omega
      nlinarith [mul_le_mul_of_nonneg_right q (le_max_right (s x - t x) 0)]
    · simp
  have hi' := sum_le_sum (s := univ) fun x _ => hi x
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hi'
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (lo.trans h) (by decide : (0:ℤ) ≤ 3)).trans hi'

end GlobalFlips
