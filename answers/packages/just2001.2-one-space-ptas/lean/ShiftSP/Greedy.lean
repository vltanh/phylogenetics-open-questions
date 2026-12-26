module
public import ShiftSP.Reference
@[expose] public noncomputable section
namespace ShiftSP
open Finset
open scoped Classical

variable {I J X : Type} [Fintype I] [Fintype J]

variable [LinearOrder I] (D : Code X J) (K : ℝ) (h : Valid D K)

theorem residual (a u v : X) (Z T : I × J → ℝ) (i : I) (r : ℝ) :
    2*r*((predict D a Z i v - predict D a T i v) -
      (predict D a Z i u - predict D a T i u)) ≤
    2*r^2*(rad D u a+rad D v a) + sq (fun k => Z (i,k)-T (i,k)) := by
  unfold predict rad sq
  simp only [add_sub_add_left_eq_sub, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro k _
  linarith only [sq_nonneg (2*r*(D.read v k-D.read a k)-(Z (i,k)-T (i,k))),
    sq_nonneg (2*r*(D.read a k-D.read u k)-(Z (i,k)-T (i,k)))]

include h in
theorem step (a : X) (Z : I × J → ℝ) (r : ℝ) (hr : 0 ≤ r) (x y : I → X) (i : I)
    (best : localCost D a Z r x i (x i) ≤ localCost D a Z r x i (y i)) :
    2*r*((past D x i (x i) + future D y i (x i)) -
        (past D x i (y i) + future D y i (y i))) ≤
      4*r^2*rad D (y i) a +
      sq (fun k => Z (i,k) - ∑ j, field D a y j (i,k)) := by
  have bound := residual D a (x i) (y i) Z (fun z => ∑ j, field D a y j z) i r
  rw [exactFuture D K h,exactFuture D K h] at bound
  unfold localCost at best
  linarith only [bound,mul_le_mul_of_nonneg_left best hr]

include h in
theorem comparison (a : X) (Z : I × J → ℝ) (r : ℝ) (hr : 0 ≤ r) (x y : I → X)
    (best : ∀ i, localCost D a Z r x i (x i) ≤ localCost D a Z r x i (y i)) :
    2*r*(score D x - score D y) ≤
      4*r^2*(∑ i, rad D (y i) a) + sq (fun z => Z z - ∑ j, field D a y j z) := by
  have g := sum_le_sum (s := univ) fun i _ => step D K h a Z r hr x y i (best i)
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← mul_sum,flipSum,flipSum] at g
  unfold score
  rw [sq,Fintype.sum_prod_type]
  unfold sq at g
  linarith only [g]

end ShiftSP
