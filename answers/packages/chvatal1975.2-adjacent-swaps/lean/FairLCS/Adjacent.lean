module
public import FairLCS.Estimate
import Mathlib.Tactic
@[expose] public noncomputable section
namespace FairLCS
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι]

theorem orthogonal {i j : ι} (ne : i ≠ j) {f : Cube ι → ℝ}
    (fixed : ∀ x, f (turn i x) = f x) :
    av (fun x => sgn x i * sgn x j * f x) = 0 := by
  have e := av_turn i (fun x => sgn x i * sgn x j * f x)
  simp only [fixed, sgn_turn, ite_true, ite_eq_right ne.symm, neg_mul] at e
  simp only [av, sum_neg_distrib, neg_div] at e ⊢
  linarith

theorem restrictSame {i j : ι} (ne : i ≠ j) {f : Cube ι → ℝ}
    (fixed : ∀ x, f (turn i x) = f x) :
    av (fun x => if x i = x j then 2 * f x else 0) = av f := by
  calc
    _ = av (fun x => f x + sgn x i * sgn x j * f x) := by
      apply av_eq
      intro x
      cases a : x i <;> cases b : x j <;> simp [sgn, a,b] <;> ring
    _ = _ := by rw [av_add, orthogonal ne fixed, add_zero]

theorem restrictOther {i j : ι} (ne : i ≠ j) {f : Cube ι → ℝ}
    (fixed : ∀ x, f (turn j x) = f x) :
    av (fun x => if x i = x j then 2 * f x else 0) = av f := by
  rw [← restrictSame ne.symm fixed]
  apply av_eq
  intro x
  simp only [@eq_comm _ (x j) (x i)]

theorem close {f : Cube ι → ℝ} {i j k : ι} (adj : Local f i j)
    (hi : k ≠ i) (hj : k ≠ j) :
    |row f i k - row f j k| ≤ flat f i + flat f j := by
  have left := restrictSame adj.1 (f := fun x => grad f i x * sgn x k)
    (by intro x; simp [grad_same, sgn_turn, hi])
  have right := restrictOther adj.1 (f := fun x => grad f j x * sgn x k)
    (by intro x; simp [grad_same, sgn_turn, hj])
  have top := restrictSame adj.1 (f := fun x => 1 - grad f i x ^ 2)
    (by intro x; rw [grad_same])
  have bot := restrictOther adj.1 (f := fun x => 1 - grad f j x ^ 2)
    (by intro x; rw [grad_same])
  rw [av_sub, av_const] at top bot
  unfold row flat
  rw [← left, ← right, ← top, ← bot, ← av_sub, ← av_add]
  apply av_abs
  intro x
  split
  next e =>
    rw [← mul_sub, ← sub_mul, abs_mul, abs_mul, sgn_abs, mul_one, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [adj.2 x e]
  next => simp

theorem opposite {f : Cube ι → ℝ} (reg : Regular f) {i j : ι} (ne : i ≠ j) (k : ι) :
    |row f i k + row f j k| ≤ 1 := by
  have zero : av (fun x => sgn x i * sgn x j) = 0 := by
    simpa only [mul_one] using orthogonal ne (f := fun x => 1) (fun _ => rfl)
  rw [symmRow f i k, symmRow f j k]
  unfold row
  have h : av (fun x => 1 + sgn x i * sgn x j) = 1 := by
    rw [av_add, av_const, zero, add_zero]
  rw [← av_add, ← h]
  apply av_abs
  intro x
  rw [← mul_add, abs_mul]
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (grad_abs reg k x))
  rcases sign_cases x i with a | a <;> rcases sign_cases x j with b | b <;> norm_num [a,b]

theorem neighbor {f : Cube ι → ℝ} (reg : Regular f) {i j k : ι}
    (adj : Local f i j) (hi : k ≠ i) (hj : k ≠ j) :
    2 * |row f i k| ≤ 1 + (flat f i + flat f j) := by
  have left := abs_le.mp (close adj hi hj)
  have right := abs_le.mp (opposite reg adj.1 k)
  rcases le_total 0 (row f i k) with a | a
  · rw [abs_of_nonneg a]; linarith
  · rw [abs_of_nonpos a]; linarith

end FairLCS
