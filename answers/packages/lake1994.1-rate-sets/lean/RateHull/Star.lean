module
public import RateHull.Mixture
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RateHull
open Finset
open scoped Classical

theorem power {p u v : ℝ} (bv : 0 ≤ v) (pos : 0 < u) (ord : v ≤ u)
    (cube : v^3 < p * u^3) {m : ℕ} (hm : 3 ≤ m) :
    v^m < p * u^m := by
  induction m,hm using Nat.le_induction with
  | base => exact cube
  | succ m _ ih =>
    rw [pow_succ,pow_succ,← mul_assoc]
    exact (mul_le_mul_of_nonneg_left ord (pow_nonneg bv m)).trans_lt
      (mul_lt_mul_of_pos_right ih pos)

theorem moment {I J : Type} [Fintype I] [Fintype J] (w : I → ℝ) (f : I → J → ℝ)
    (p u v : ℝ) (pos : ∀ i, 0 ≤ w i) (mass : ∑ i, w i ≤ 1)
    (bv : 0 ≤ v) (bu : 0 < u) (ord : v ≤ u) (cube : v^3 < p * u^3)
    (bound : ∀ i j, |f i j| ≤ v) (size : 3 ≤ Fintype.card J) :
    0 < p * u ^ Fintype.card J + ∑ i, w i * ∏ j, f i j := by
  have h : |∑ i, w i * ∏ j, f i j| ≤ v ^ Fintype.card J := by
    calc
      _ ≤ ∑ i, |w i * ∏ j, f i j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, w i * v ^ Fintype.card J := by
        apply sum_le_sum
        intro i _
        rw [abs_mul,abs_of_nonneg (pos i),Finset.abs_prod]
        apply mul_le_mul_of_nonneg_left _ (pos i)
        simpa using (prod_le_prod₀ (s := univ) (fun j _ => abs_nonneg (f i j))
          (fun j _ => bound i j))
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_of_le_one_left (pow_nonneg bv _) mass
  linarith [(abs_le.mp h).1,power bv bu ord cube size]

theorem star {I J : Type} [Fintype I] [Fintype J] (w : I → ℝ) (f : I → J → ℝ)
    (u : J → ℝ) (r : ℝ) :
    ∑ i, w i * ∏ j, (Real.exp (-r*u j) * f i j) =
      Real.exp (-r * ∑ j, u j) * ∑ i, w i * ∏ j, f i j := by
  rw [mul_sum,mul_sum,Real.exp_sum]
  apply sum_congr rfl
  intro i _
  rw [prod_mul_distrib]
  ring

theorem cover {X Y Z : Type} [MetricSpace Y] [MetricSpace Z]
    (obs : X → Y) (goal : X → Z) (net : Set X) (x : X) (y : Y)
    (a b : ℝ) (mesh : ∀ u, ∃ v ∈ net, dist (obs v) (obs u) ≤ b ∧ dist (goal v) (goal u) ≤ b)
    (error : dist (obs x) y ≤ a) :
    ∃ v ∈ net, dist (obs v) y ≤ a+b ∧ dist (goal v) (goal x) ≤ b := by
  obtain ⟨v,hv,u,w⟩ := mesh x
  exact ⟨v,hv,by linarith [dist_triangle (obs v) (obs x) y],w⟩

theorem residual {X Y : Type} [MetricSpace Y]
    (obs : X → Y) (v : X) (y z : Y)
    (a b : ℝ) (data : dist y z ≤ a) (kept : dist (obs v) y ≤ a+b) :
    dist (obs v) z ≤ 2*a+b := by
  linarith [dist_triangle (obs v) y z]

end RateHull
