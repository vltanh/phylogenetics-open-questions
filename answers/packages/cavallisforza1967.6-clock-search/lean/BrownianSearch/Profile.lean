module
public import BrownianSearch.Energy
import Mathlib.Tactic
@[expose] public noncomputable section
namespace BrownianSearch
open Finset
open scoped Classical

open Real

theorem scaleFit (p D Q s t : ℝ) (d : ℕ) (pp : 0 < p) (dp : 0 < (d : ℝ))
    (det : 0 < D) (sp : 0 < s) (tp : 0 < t) (fit : Q = p*d*s) (ne : s ≠ t) :
    unitCost p d D Q s < unitCost p d D Q t := by
  have e := Real.log_lt_sub_one_of_pos (div_pos sp tp) (fun h => ne ((div_eq_one_iff_eq tp.ne').mp h))
  rw [Real.log_div sp.ne' tp.ne'] at e
  have r := mul_lt_mul_of_pos_left e (mul_pos pp dp)
  unfold unitCost objective
  rw [Real.log_mul (by positivity) det.ne', Real.log_mul (by positivity) det.ne',
    Real.log_pow, Real.log_pow, fit, mul_div_cancel_right₀ _ sp.ne', mul_div_assoc]
  linarith

theorem compareScores (p D E P : ℝ) (pp : 0 < p) (a : 0 < D) (b : 0 < E) :
    objective p D P ≤ objective p E P ↔ D ≤ E := by
  unfold objective
  rw [add_le_add_iff_right, mul_le_mul_iff_right₀ pp, Real.log_le_log_iff a b]

theorem face (p t d m n : ℝ) (D M N : ℝ → ℝ) (hd : 0 < D t) (hm : 0 < M t)
    (dd : HasDerivAt D d t) (dm : HasDerivAt M m t) (dn : HasDerivAt N n t)
    (best : IsLocalMin (fun x => objective p (D x) (N x / M x)) t) :
    faceEquation p (D t) (M t) (N t) d m n = 0 := by
  have h := best.hasDerivAt_eq_zero
    (((dd.log hd.ne').const_mul p).add (dn.div dm hm.ne'))
  unfold faceEquation
  field_simp at h
  linarith

theorem reduced (p d D M N a b c : ℝ) (pos : 0 < M) (fit : N = p*d*M)
    (crit : faceEquation p D M N a b c = 0) :
    D * (c - p*d*b) + p*M*a = 0 := by
  apply mul_left_cancel₀ pos.ne'
  unfold faceEquation at crit
  rw [fit] at crit
  linarith

theorem bestFace {X : Type*} (A K : Set X) (D : X → ℝ)
    (att : ∃ x ∈ A, ∀ y ∈ A, D x ≤ D y)
    (crit : ∀ x ∈ A, (∀ y ∈ A, D x ≤ D y) → x ∈ K)
    (s : X) (hs : s ∈ A) (stop : ¬ ∃ z ∈ K, D z < D s) :
    s ∈ A ∧ ∀ y ∈ A, D s ≤ D y := by
  obtain ⟨x, hx, least⟩ := att
  have e : D s ≤ D x := le_of_not_gt (fun h => stop ⟨x, crit x hx least, h⟩)
  exact ⟨hs, fun y hy => e.trans (least y hy)⟩

theorem collapse (p C B u : ℝ) (pp : 0 < p) (hu : 0 < u) :
    ∃ t : ℝ, 0 < t ∧ t < u ∧ ∀ R ≤ C, p * Real.log t + R < B := by
  let a := Real.exp ((B-C)/p)
  let t := min a u / 2
  have pa : 0 < a := Real.exp_pos _
  have pt : 0 < t := by unfold t; positivity
  have ta : t < a := by unfold t; linarith [min_le_left a u]
  have tu : t < u := by unfold t; linarith [min_le_right a u]
  have h := Real.log_lt_log pt ta
  unfold a at h
  rw [Real.log_exp, lt_div_iff₀ pp] at h
  exact ⟨t, pt, tu, fun R hR => by linarith⟩

end BrownianSearch
