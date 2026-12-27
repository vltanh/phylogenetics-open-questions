import MixtureGapMAP.Defs

open Finset
open scoped BigOperators

namespace MixtureGapMAP

private theorem rescale_tail {K : Type*} [Fintype K] (a r : K → ℝ)
    (h : ℕ) (s : ℝ) (n : ℕ) :
    tilted s h a r n = tail (fun k => s ^ h * a k * (1 - r k)) (fun k => s * r k) n := by
  unfold tilted completed tail
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [pow_add, mul_pow]
  ring

private theorem nonnegative_tail_convex {K : Type*} [Fintype K] (a r : K → ℝ) (n : ℕ)
    (ha : ∀ k, 0 ≤ a k) (hr : ∀ k, 0 ≤ r k) :
    (tail a r (n+1)) ^ 2 ≤ tail a r n * tail a r (n+2) := by
  let x := fun k => Real.sqrt (a k * r k ^ n)
  let y := fun k => x k * r k
  have square (k : K) : (x k) ^ 2 = a k * r k ^ n :=
    Real.sq_sqrt (mul_nonneg (ha k) (pow_nonneg (hr k) _))
  have xy (k : K) : x k * y k = a k * r k ^ (n+1) := by
    calc
      _ = (x k) ^ 2 * r k := by unfold y; ring
      _ = _ := by rw [square, pow_succ]; ring
  have yy (k : K) : (y k) ^ 2 = a k * r k ^ (n+2) := by
    unfold y
    rw [mul_pow, square, pow_add]
    ring
  have cs := sum_mul_sq_le_sq_mul_sq (s := (univ : Finset K)) (f := x) (g := y)
  simpa only [xy, square, yy, tail] using cs

theorem tilted_log_convex {K : Type*} [Fintype K]
    (a r : K → ℝ) (h : ℕ) (s : ℝ) (n : ℕ)
    (ha : ∀ k, 0 ≤ a k) (hr : ∀ k, 0 ≤ r k ∧ r k < 1) (hs : 0 ≤ s) :
    (tilted s h a r (n+1))^2 ≤ tilted s h a r n * tilted s h a r (n+2) := by
  simp_rw [rescale_tail]
  exact nonnegative_tail_convex _ _ n
    (fun k => mul_nonneg (mul_nonneg (pow_nonneg hs _) (ha k)) (sub_nonneg.mpr (hr k).2.le))
    (fun k => mul_nonneg hs (hr k).1)

private theorem later_ratio (w : ℕ → ℝ) (h : ℕ)
    (positive : ∀ k ≥ h, 0 < w k)
    (convex : ∀ k ≥ h, (w (k+1))^2 ≤ w k * w (k+2))
    (start finish : ℕ) (inTail : h ≤ start) (ordered : start ≤ finish) :
    w (start+1) * w finish ≤ w (finish+1) * w start := by
  have adjacent (k : ℕ) (hk : h ≤ k) :
      w (k+1) / w k ≤ w (k+2) / w (k+1) := by
    apply (div_le_div_iff₀ (positive k hk) (positive (k+1) (by omega))).mpr
    nlinarith [convex k hk]
  have monotone : w (start+1) / w start ≤ w (finish+1) / w finish := by
    induction finish, ordered using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact ih.trans (adjacent k (inTail.trans hk))
  exact (div_le_div_iff₀ (positive start inTail) (positive finish (inTail.trans ordered))).mp monotone

theorem candidate_recrossing (w prefixScore : ℕ → ℝ) (h earlier later current future : ℕ)
    (hw : ∀ k ≥ h, 0 < w k)
    (hc : ∀ k ≥ h, (w (k+1))^2 ≤ w k * w (k+2))
    (hp : 0 ≤ prefixScore earlier ∧ 0 ≤ prefixScore later)
    (hst : earlier < later) (hd : later + h ≤ current) (ht : current ≤ future)
    (hwin : candidate w prefixScore later current ≤ candidate w prefixScore earlier current) :
    candidate w prefixScore later future ≤ candidate w prefixScore earlier future := by
  induction future, ht using Nat.le_induction with
  | base => exact hwin
  | succ time htime ih =>
    have right : h ≤ time-later := by omega
    have cross := later_ratio w h hw hc (time-later) (time-earlier) right (by omega)
    have short_pos := hw (time-later) right
    have next_pos := hw (time-later+1) (by omega)
    unfold candidate at ih ⊢
    rw [show time+1-later = time-later+1 by omega, show time+1-earlier = time-earlier+1 by omega]
    apply (mul_le_mul_iff_of_pos_right short_pos).mp
    calc
      (prefixScore later * w (time-later+1)) * w (time-later)
          = (prefixScore later * w (time-later)) * w (time-later+1) := by ring
      _ ≤ (prefixScore earlier * w (time-earlier)) * w (time-later+1) :=
          mul_le_mul_of_nonneg_right ih next_pos.le
      _ ≤ (prefixScore earlier * w (time-earlier+1)) * w (time-later) := by
          simpa only [mul_left_comm, mul_assoc, mul_comm] using mul_le_mul_of_nonneg_left cross hp.1

end MixtureGapMAP
