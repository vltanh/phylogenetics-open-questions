module
public import ClockRegions.Experiment
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ClockRegions
open Finset Filter Topology
open scoped Classical

variable {X : Type} [Fintype X]

theorem direction (p q v : X → ℝ) (hp : ∀ x, 0 < p x)
    (hmax : ∀ t : ℝ, 0 < t → t < 1 →
      affinity (fun x => (1-t)*p x + t*v x) q ≤ affinity p q) :
    expect v (weight p q) ≤ affinity p q := by
  let F := fun t : ℝ => affinity (fun x => (1-t)*p x + t*v x) q
  have h0 : F 0 = affinity p q := by simp [F]
  have deriv : HasDerivAt F ((expect v (weight p q) - affinity p q) / 2) 0 := by
    unfold F affinity expect
    rw [← sum_sub_distrib, sum_div]
    refine HasDerivAt.fun_sum (A := fun x t =>
      Real.sqrt ((1-t)*p x + t*v x) * Real.sqrt (q x)) ?_
    intro x _
    have line : HasDerivAt (fun t : ℝ => (1-t)*p x + t*v x) (v x - p x) 0 := by
      simpa [sub_eq_add_neg, add_comm] using
        (((hasDerivAt_id' (0 : ℝ)).const_sub 1).mul_const (p x)).fun_add
          (hasDerivAt_mul_const (x := 0) (v x))
    have root := line.sqrt (by simpa using (hp x).ne')
    simp only [sub_zero, one_mul, zero_mul, add_zero] at root
    apply (root.mul_const (Real.sqrt (q x))).congr_deriv
    have hs := (Real.sqrt_pos.mpr (hp x)).ne'
    unfold weight
    field_simp
    rw [Real.sq_sqrt (hp x).le]
    ring
  have hn : (expect v (weight p q) - affinity p q) / 2 ≤ 0 := by
    apply le_of_tendsto deriv.tendsto_slope_zero_right
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with t ht
    rw [zero_add, h0, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le)
      (sub_nonpos.mpr (hmax t ht.1 ht.2))
  linarith only [hn]

end ClockRegions
