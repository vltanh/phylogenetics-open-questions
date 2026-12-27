module
public import FairLCS.Spectral
import Mathlib.Tactic
@[expose] public noncomputable section
namespace FairLCS
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem sign_cases (x : Cube ι) (i : ι) : sgn x i = 1 ∨ sgn x i = -1 := by
  unfold sgn
  split <;> simp

theorem linear_turn (a : ι → ℝ) (i : ι) (x : Cube ι) :
    LinearSum a (turn i x) = LinearSum a x - 2 * a i * sgn x i := by
  unfold LinearSum
  rw [← sub_eq_zero]
  have e : ∑ k, (a k * sgn (turn i x) k - a k * sgn x k) = -(2 * a i * sgn x i) := by
    rw [sum_eq_single i]
    · rw [sgn_turn, ite_eq_left rfl]
      ring
    · intro k _ h
      rw [sgn_turn, ite_eq_right h, sub_self]
    · simp
  rw [sum_sub_distrib] at e
  linarith

theorem pairAvg (i : ι) (f g : Cube ι → ℝ)
    (eq : ∀ x, f x + f (turn i x) = g x + g (turn i x)) :
    av f = av g := by
  have e := av_eq eq
  rw [av_add, av_add, av_turn, av_turn] at e
  linarith

theorem sign1 (a : ι → ℝ) (i : ι) :
    av (fun x => sgn x i * LinearSum a x ^ 1) =
      a i := by
  have h := pairAvg i (fun x => sgn x i * LinearSum a x ^ 1)
    (fun x => a i) (by
      intro x
      rw [sgn_turn, ite_eq_left rfl, linear_turn]
      rcases sign_cases x i with e | e <;> rw [e] <;> ring)
  simpa only [av_const] using h

theorem sign3 (a : ι → ℝ) (i : ι) :
    av (fun x => sgn x i * LinearSum a x ^ 3) =
      3 * a i * (av fun x => LinearSum a x ^ 2) - 2 * a i ^ 3 := by
  have h := pairAvg i (fun x => sgn x i * LinearSum a x ^ 3)
    (fun x => 3 * a i * LinearSum a x ^ 2 - 2 * a i ^ 3) (by
      intro x
      rw [sgn_turn, ite_eq_left rfl, linear_turn]
      rcases sign_cases x i with e | e <;> rw [e] <;> ring)
  simpa only [av_add, av_sub, av_const, av_mul] using h

theorem sign5 (a : ι → ℝ) (i : ι) :
    av (fun x => sgn x i * LinearSum a x ^ 5) =
      5 * a i * (av fun x => LinearSum a x ^ 4) - 20 * a i ^ 3 * (av fun x => LinearSum a x ^ 2) + 16 * a i ^ 5 := by
  have h := pairAvg i (fun x => sgn x i * LinearSum a x ^ 5)
    (fun x => 5 * a i * LinearSum a x ^ 4 - 20 * a i ^ 3 * LinearSum a x ^ 2 + 16 * a i ^ 5) (by
      intro x
      rw [sgn_turn, ite_eq_left rfl, linear_turn]
      rcases sign_cases x i with e | e <;> rw [e] <;> ring)
  simpa only [av_add, av_sub, av_const, av_mul] using h

theorem expand (a : ι → ℝ) (k : ℕ) :
    av (fun x => LinearSum a x ^ (k+1)) =
      ∑ i, a i * av (fun x => sgn x i * LinearSum a x ^ k) := by
  simp_rw [← av_mul]
  rw [← av_sum]
  apply av_eq
  intro x
  simp_rw [← mul_assoc, ← sum_mul]
  exact pow_succ' _ _

theorem second (a : ι → ℝ) : av (fun x => LinearSum a x ^ 2) = energy a := by
  rw [expand a 1]
  simp_rw [sign1, energy, sq]

theorem fourth (a : ι → ℝ) : av (fun x => LinearSum a x ^ 4) =
    3 * energy a ^ 2 - 2 * ∑ i, a i ^ 4 := by
  rw [expand a 3]
  simp_rw [sign3, second]
  rw [show 3 * energy a ^ 2 = 3 * energy a * ∑ i, (a i)^2 by unfold energy; ring,
    mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem sixth (a : ι → ℝ) : av (fun x => LinearSum a x ^ 6) =
    15 * energy a ^ 3 - 30 * energy a * (∑ i, a i ^ 4) + 16 * ∑ i, a i ^ 6 := by
  rw [expand a 5]
  simp_rw [sign5, second]
  calc
    _ = (5 * av (fun x => LinearSum a x ^ 4)) * (∑ i, a i ^ 2) -
        20 * energy a * (∑ i, a i ^ 4) + 16 * ∑ i, a i ^ 6 := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [fourth]; unfold energy; ring

theorem correlation (f : Cube ι → ℝ) (i : ι) :
    av (fun x => grad f i x * LinearSum (row f i) x) = energy (row f i) := by
  unfold LinearSum
  simp_rw [mul_sum, mul_left_comm (grad f i _) (row f i _)]
  rw [av_sum]
  unfold energy
  apply sum_congr rfl
  intro k _
  rw [av_mul, sq]
  rfl

end FairLCS
