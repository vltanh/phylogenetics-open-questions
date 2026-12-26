module
public import FairLCS.Moments
import Mathlib.Tactic
@[expose] public noncomputable section
namespace FairLCS
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι]

theorem gap_pos {f : Cube ι → ℝ} (reg : Regular f) (i : ι) : 0 ≤ gap f i := by
  let S := LinearSum (row f i)
  have b := av_le (f := fun _ : Cube ι => (0 : ℝ))
    (g := fun x => (grad f i x)^2 - 2 * (grad f i x * S x) + S x ^ 2)
    (fun x => by nlinarith [sq_nonneg (grad f i x - S x)])
  unfold S at b
  rw [av_const, av_add, av_sub, av_mul, second, correlation] at b
  have p := flat_pos reg i
  unfold flat at p
  unfold gap
  linarith

theorem polynomial (s g : ℝ) (bound : |g| ≤ 1) :
    10 + 12 * s ^ 4 - 21 * s ^ 2 - s ^ 6 ≤ 54 * (1 + s^2 - 2 * (g * s)) := by
  have aux (x : ℝ) : (10 - x^2) * (x^2 - 1)^2 ≤ 54 * (1 + x^2 - 2 * x) := by
    have p := mul_nonneg (mul_nonneg (sq_nonneg (x-1)) (sq_nonneg (x-2)))
      (show 0 ≤ x^2 + 6*x + 11 by nlinarith [sq_nonneg (x+3)])
    linarith
  have h := abs_le.mp bound
  rcases le_total 0 s with pos | neg
  · nlinarith [aux s, mul_le_mul_of_nonneg_right h.2 pos]
  · nlinarith [aux (-s), mul_le_mul_of_nonpos_right h.1 neg]

theorem momentBound {f : Cube ι → ℝ} (reg : Regular f) (i : ι) :
    10 + 36 * energy (row f i) ^ 2 - 21 * energy (row f i) - 15 * energy (row f i) ^ 3 +
      (30 * energy (row f i) - 24) * (∑ k, (row f i k)^4) -
      16 * (∑ k, (row f i k)^6) ≤ 54 * gap f i := by
  have h := av_le fun x => polynomial (LinearSum (row f i) x) (grad f i x) (grad_abs reg i x)
  simp only [av_add, av_sub, av_const, av_mul, second, fourth, sixth, correlation] at h
  unfold gap
  linarith

theorem numeric (u q r D : ℝ) (gu : 0 ≤ u) (gd : 0 ≤ D) (gq : 0 ≤ q)
    (qb : 4 * q ≤ 1 + 3 * D) (rb : 4 * r ≤ (1 + 3 * D) * q)
    (h : 10 + 36 * (1-u)^2 - 21 * (1-u) - 15 * (1-u)^3 +
      (30 * (1-u) - 24) * q - 16 * r ≤ 54 * u) :
    3 ≤ 20 * u + 4 * D := by
  by_contra! small
  have hu : u ≤ 3 / 20 := by linarith
  have hq : q ≤ 13 / 16 := by linarith
  have low : -(5/2) - 6 * D ≤ 2 - 30 * u - 12 * D := by linarith
  have a := mul_le_mul_of_nonneg_right low gq
  have b := mul_le_mul_of_nonneg_left hq gd
  have c := mul_le_mul_of_nonneg_right hu gu
  have d := pow_nonneg gu 3
  linarith

theorem localCost {f : Cube ι → ℝ} (reg : Regular f) (i : ι) (D : ℝ)
    (gd : 0 ≤ D) (bound : ∀ k, 2 * |row f i k| ≤ 1 + D) :
    3 ≤ 20 * gap f i + 4 * D := by
  have hb (k : ι) : 4 * (row f i k)^2 ≤ 1 + 3 * D := by
    have le : |row f i k| ≤ 1 := by
      have h := av_abs (f := fun x => grad f i x * sgn x k) (h := fun _ => 1)
        (fun x => by simpa [abs_mul] using grad_abs reg i x)
      rwa [av_const] at h
    have a := abs_nonneg (row f i k)
    nlinarith [mul_le_mul_of_nonneg_right (bound k) a,
      mul_le_mul_of_nonneg_left le gd, sq_abs (row f i k)]
  apply numeric (gap f i) (∑ k, (row f i k)^4) (∑ k, (row f i k)^6) D
    (gap_pos reg i) gd (by positivity)
  · have v : energy (row f i) ≤ 1 := sub_nonneg.mp (gap_pos reg i)
    apply le_trans _ (mul_le_of_le_one_right (by positivity : 0 ≤ 1 + 3*D) v)
    unfold energy
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro k _
    linarith [mul_le_mul_of_nonneg_right (hb k) (sq_nonneg (row f i k))]
  · rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro k _
    linarith [mul_le_mul_of_nonneg_right (hb k) (show 0 ≤ row f i k ^ 4 by positivity)]
  · unfold gap
    rw [sub_sub_cancel]
    exact momentBound reg i

end FairLCS
