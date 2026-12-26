module
public import MixtureRisk.Geometry
public import MixtureRisk.Rates
import Mathlib.Tactic
@[expose] public noncomputable section
namespace MixtureRisk
open Finset
open scoped Classical

variable {I : Type} [Fintype I]

private theorem laplace_pos (w R : I → ℝ) (hw : law w) (x : ℝ) : 0 < laplace w R x := by
  obtain ⟨i, hi, h⟩ := exists_lt_of_sum_lt
    (show (∑ _ : I, (0 : ℝ)) < ∑ i, w i by simp [hw.2])
  exact sum_pos' (fun k _ => mul_nonneg (hw.1 k) (Real.exp_pos _).le)
    ⟨i, hi, mul_pos h (Real.exp_pos _)⟩

theorem strict_distance (w R : I → ℝ) (hw : law w) (hr : ∀ i, 0 ≤ R i) (j : I)
    (wj : 0 < w j) (pj : 0 < R j) : StrictMono (dist w R) := by
  intro x y hxy
  apply neg_lt_neg
  apply Real.log_lt_log (laplace_pos w R hw y)
  unfold laplace mean attenuation
  apply sum_lt_sum
  · intro i _
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hxy.le (neg_nonpos.mpr (hr i)))) (hw.1 i)
  · refine ⟨j, mem_univ _, ?_⟩
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
      (mul_lt_mul_of_neg_left hxy (neg_neg_of_pos pj))) wj

theorem exchange (w R : I → ℝ) (hw : law w) (i j : I)
    (wi : 0 < w i) (wj : 0 < w j) (lt : R i < R j)
    (s b d : ℝ) (hb : 0 < b) (hd : 0 < d) :
    dist w R s + dist w R (s+b+d) < dist w R (s+b) + dist w R (s+d) := by
  have pos := laplace_pos w R hw
  have h : laplace w R (s+b) * laplace w R (s+d) < laplace w R s * laplace w R (s+b+d) :=
    pairing w R hw i j wi wj lt s b d hb hd
  have hlog := Real.log_lt_log (mul_pos (pos _) (pos _)) h
  rw [Real.log_mul (pos _).ne' (pos _).ne', Real.log_mul (pos _).ne' (pos _).ne'] at hlog
  unfold dist
  rw [← neg_add, ← neg_add]
  exact neg_lt_neg hlog

theorem continuous_distance (w R : I → ℝ) (hw : law w) : Continuous (dist w R) := by
  have h : Continuous (laplace w R) := by
    unfold laplace mean attenuation
    fun_prop
  exact (h.log (fun x => (laplace_pos w R hw x).ne')).neg

end MixtureRisk
