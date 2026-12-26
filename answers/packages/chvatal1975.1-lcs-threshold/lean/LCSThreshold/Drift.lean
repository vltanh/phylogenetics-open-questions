module
public import LCSThreshold.Rules
public import LCSThreshold.Witness
public import LCSThreshold.Main
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LCSThreshold
open Finset Filter
open scoped Classical


private theorem avg_shift {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) (c : ℝ) :
    avg (fun x => f x + c) = avg f + c := by
  have pos : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold avg
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  field_simp

theorem accumulate {n steps : ℕ} (r K : ℝ) (rule : drift n steps r K) :
    (steps:ℝ)*r ≤ avg (diagonal (n := n)) + K := by
  obtain ⟨Y,init,move,last⟩ := rule
  have inc (i : ℕ) (lt : i < steps) : avg (Y i) + r ≤ avg (Y (i+1)) := by
    obtain ⟨e,h⟩ := move i lt
    have z := sum_le_sum (s := univ) fun p _ => h p
    rw [← mul_sum,sum_add_distrib (f := Y (i+1)),e.sum_comp (Y (i+1))] at z
    rw [← avg_shift]
    exact div_le_div_of_nonneg_right (by linarith only [z]) (by positivity)
  have lower (k : ℕ) (hk : k ≤ steps) : (k:ℝ)*r ≤ avg (Y k) := by
    induction k with
    | zero =>
      rw [Nat.cast_zero,zero_mul]
      exact div_nonneg (sum_nonneg (fun p _ => init p)) (Nat.cast_nonneg _)
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (add_le_add_left (ih (by omega)) r).trans (inc k hk)
  refine (lower steps le_rfl).trans ?_
  rw [← avg_shift]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun p _ => last p)) (by positivity)

theorem asymptotic_rate (w : ℕ) (r K : ℝ)
    (rule : ∀ n, w ≤ n → drift n (n-w) r K) : 2*r ≤ lcsConstant := by
  by_contra! bad
  let s := 2*r-lcsConstant
  have pos : 0 < s := sub_pos.mpr bad
  have top : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have log : Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1) / ((n:ℝ)+1)) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp top
  have h := (tendsto_natCast_div_add_atTop (1:ℝ)).mul_const (3*s^2/4)
  have k := log.add (top.const_div_atTop (2*s*((w:ℝ)*r+K)))
  have contradiction : 1*(3*s^2/4) ≤ 0+0 := by
    apply le_of_tendsto_of_tendsto h k
    filter_upwards [eventually_ge_atTop w,eventually_gt_atTop 0] with n nw nn
    have f := accumulate _ _ (rule n nw)
    rw [Nat.cast_sub nw] at f
    have g := mean_le_constant nn
    unfold normalizedExpectation at g
    have le := (div_le_iff₀ (by positivity)).mp g
    have id : 2*r = s + lcsConstant := by unfold s; ring
    have bound : n*(3*s^2/4) ≤ Real.log (n+1) + 2*s*((w:ℝ)*r+K) := by
      linarith only [diagonal_bound n s pos, mul_le_mul_of_nonneg_left f pos.le,
        mul_le_mul_of_nonneg_left le pos.le, congrArg (fun x => s*n*x) id]
    rw [← mul_div_right_comm,← add_div]
    exact div_le_div_of_nonneg_right bound (by positivity)
  nlinarith only [contradiction,sq_pos_of_pos pos]

end LCSThreshold
