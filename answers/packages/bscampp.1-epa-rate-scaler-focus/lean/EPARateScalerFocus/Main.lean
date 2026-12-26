module
public import EPARateScalerFocus.Cherry
public import EPARateScalerFocus.Delta
public import EPARateScalerFocus.Layout
public import EPARateScalerFocus.Capped
public import EPARateScalerFocus.Optimum
import Mathlib.Tactic
@[expose] public noncomputable section
namespace EPARateScalerFocus
open Finset Filter
open scoped Classical

theorem capped_total_bounds {Site Rate : Type*} [Fintype Site] [Fintype Rate] [Nonempty Rate]
    (scale : ℝ) (cap : ℕ) (w : Site → ℝ) (scaled : Site → Rate → ℝ)
    (c d : Site → Rate → ℤ) (m M : Site → ℤ)
    (hs : 1 < scale) (hw : ∀ i, 0 ≤ w i)
    (hn : ∀ i r, 0 ≤ scaled i r) (hp : ∀ i, 0 < ∑ r, scaled i r)
    (errors : ∀ i r, m i ≤ d i r - c i r ∧ d i r - c i r ≤ M i) :
    (∑ i, w i * (-(M i : ℝ) * Real.log scale)) ≤
      (∑ i, w i * Real.log (cappedSite scale cap (scaled i) (d i))) -
      (∑ i, w i * Real.log (cappedSite scale cap (scaled i) (c i))) ∧
    (∑ i, w i * Real.log (cappedSite scale cap (scaled i) (d i))) -
      (∑ i, w i * Real.log (cappedSite scale cap (scaled i) (c i))) ≤
      ∑ i, w i * (-(m i : ℝ) * Real.log scale) := by
  have each (i : Site) := capped_log_bounds scale cap (scaled i) (c i) (d i)
    (m i) (M i) hs (hn i) (hp i) (errors i)
  simp only [← sum_sub_distrib, ← mul_sub]
  exact ⟨sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (each i).1 (hw i),
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (each i).2 (hw i)⟩

theorem relative_cap {Rate : Type*} [Fintype Rate] [Nonempty Rate]
    (cap : ℕ) (c : Rate → ℤ) (r : Rate) :
    effective cap c r = floorCount c + min (c r - floorCount c) (cap : ℤ) := by
  unfold effective
  omega

end EPARateScalerFocus
