module
public import StretchRates.Likelihood
import Mathlib.Tactic
@[expose] public noncomputable section
namespace StretchRates
open Finset
open scoped Classical

variable {I : Type} [Fintype I] {A : Type}

theorem end_one (w p : I → ℝ) (b : ℝ) (hw : Law w) (i : I) :
    paths w b [p] i = p i := by
  rw [paths,predict]
  simp [mean,paths,hw.2]

theorem repeat_two (w p : I → ℝ) (b : ℝ) (hw : Law w) :
    run w p b 2 - mean w p ^ 2 = b * variance w p := by
  have a (i : I) :
      w i * paths w b [p,p] i =
        b * (w i * p i ^ 2) + (1-b) * mean w p * (w i * p i) := by
    rw [paths,predict,end_one w p b hw,show paths w b [p] = p from funext (end_one w p b hw)]
    ring
  change ∑ i, w i * paths w b [p,p] i - mean w p ^ 2 = _
  simp only [a,sum_add_distrib,← mul_sum,variance,moment,mean]
  ring

theorem skip_one (w p : I → ℝ) (b : ℝ) (hw : Law w) :
    lag w p b - mean w p ^ 2 = b^2 * variance w p := by
  let u : I → ℝ := fun _ => 1
  have mid (i : I) : paths w b [u,p] i = b * p i + (1-b) * mean w p := by
    rw [paths,predict,show paths w b [p] = p from funext (end_one w p b hw)]
    simp [u]
  have avg : mean w (paths w b [u,p]) = mean w p := by
    unfold mean
    simp only [mid, mul_add, sum_add_distrib,← sum_mul,hw.2,mean]
    have scale : ∑ i, w i * (b * p i) = b * ∑ i, w i * p i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [scale]
    ring
  have a (i : I) :
      w i * paths w b [p,u,p] i =
        b^2 * (w i * p i ^ 2) + (1-b^2) * mean w p * (w i * p i) := by
    rw [paths,predict,avg,mid]
    ring
  change ∑ i, w i * paths w b [p,u,p] i - mean w p ^ 2 = _
  simp only [a,sum_add_distrib,← mul_sum,variance,moment,mean]
  ring

theorem recover (w p : I → ℝ) (b : ℝ) (hw : Law w) (mem : b ≠ 0)
    (var : variance w p ≠ 0) :
    (lag w p b - mean w p ^ 2) / (run w p b 2 - mean w p ^ 2) = b := by
  rw [skip_one w p b hw,repeat_two w p b hw]
  exact (div_eq_iff (mul_ne_zero mem var)).mpr (by ring)

end StretchRates
