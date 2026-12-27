module
public import EPARateScalerFocus.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace EPARateScalerFocus
open Finset Filter
open scoped Classical

theorem scaler_index_relation (rates start localSite rate : ℕ)
    (hrates : 1 ≤ rates) (hrate : rate < rates) :
    correctIndex rates start localSite rate =
      observedIndex rates start localSite rate + (rates - 1) * start := by
  have _valid := hrate
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show rates ≠ 0 by omega)
  rw [hn]
  simp only [correctIndex, observedIndex, Nat.succ_sub_one, Nat.succ_eq_add_one]
  ring

theorem scaler_layout_agrees (rates start localSite rate : ℕ)
    (hrates : 1 ≤ rates) (hrate : rate < rates) :
    correctIndex rates start localSite rate = observedIndex rates start localSite rate ↔
      start = 0 ∨ rates = 1 := by
  rw [scaler_index_relation rates start localSite rate hrates hrate]
  simp only [Nat.add_eq_left, Nat.mul_eq_zero]
  omega

theorem scaler_shift_round_trip (rates : ℕ) (perRate : Bool) (offset : ℤ) :
    scalerShift rates perRate offset + scalerShift rates perRate (-offset) = 0 := by
  simp only [scalerShift, neg_mul, add_neg_cancel]

theorem exact_compensation (scale contribution : ℝ) (counter counterError : ℤ)
    (hs : 1 < scale) :
    scale ^ counter * contribution * scale ^ (-(counter + counterError)) =
      contribution * scale ^ (-counterError) := by
  have h : scale ≠ 0 := by linarith
  rw [mul_comm (scale ^ counter), mul_assoc, ← zpow_add₀ h]
  ring_nf

theorem mixture_score_bounds {Rate : Type*} [Fintype Rate] [Nonempty Rate]
    (scale : ℝ) (contribution : Rate → ℝ) (δ : Rate → ℤ) (m M : ℤ)
    (hs : 1 < scale) (positive : ∀ r, 0 < contribution r)
    (errors : ∀ r, m ≤ δ r ∧ δ r ≤ M) :
    scale ^ (-M) ≤ recoveredSite scale contribution δ / (∑ r, contribution r) ∧
      recoveredSite scale contribution δ / (∑ r, contribution r) ≤ scale ^ (-m) := by
  have ht : 0 < ∑ r, contribution r := sum_pos (fun r _ => positive r) univ_nonempty
  rw [le_div_iff₀ ht, div_le_iff₀ ht, mul_sum, mul_sum]
  unfold recoveredSite
  constructor
  · refine sum_le_sum fun r _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (zpow_le_zpow_right₀ hs.le (neg_le_neg (errors r).2)) (positive r).le
  · refine sum_le_sum fun r _ => ?_
    rw [mul_comm _ (contribution r)]
    exact mul_le_mul_of_nonneg_left
      (zpow_le_zpow_right₀ hs.le (neg_le_neg (errors r).1)) (positive r).le

theorem strict_rank_stability {Edge : Type*} (truth observed : Edge → ℝ)
    (best : Edge) (E : ℝ) (hE : 0 ≤ E)
    (bound : ∀ e, |observed e - truth e| ≤ E)
    (margin : ∀ e, e ≠ best → 2 * E < truth best - truth e) :
    ∀ e, e ≠ best → observed e < observed best := by
  intro e he
  have _radius := hE
  linarith only [(abs_le.mp (bound best)).1, (abs_le.mp (bound e)).2, margin e he]

end EPARateScalerFocus
