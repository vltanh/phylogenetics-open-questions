module
public import ParametricIntersections.Halving
public import ParametricIntersections.Bounds
public import ParametricIntersections.Endpoints
public import ParametricIntersections.Spacing
public import ParametricIntersections.Loss
public import ParametricIntersections.Blocks
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ParametricIntersections
open Finset
open scoped Classical


theorem inward (h j : ℤ) :
    tilt h j ≤ tilt h (h / 2) ∧ (tilt h j = tilt h (h / 2) → h / 2 ≤ j) := by
  let l := h/2
  change tilt h j ≤ tilt h l ∧ (tilt h j = tilt h l → l ≤ j)
  have a : 2*l ≤ h := by unfold l; omega
  have b : h ≤ 2*l+1 := by unfold l; omega
  rcases lt_or_ge j l with lt|ge
  · have p := mul_pos (sub_pos.mpr lt) (by omega : 0 < h-l-j)
    unfold tilt
    constructor
    · nlinarith
    · intro e
      nlinarith
  · refine ⟨?_,fun _ => ge⟩
    rcases ge.eq_or_lt with e|u
    · exact e ▸ le_rfl
    have p := mul_nonneg (sub_nonneg.mpr ge) (by omega : 0 ≤ j+l-h)
    unfold tilt
    nlinarith

theorem exact_run (h : ℕ) (hp : 0 < h) : Halves h (Nat.log 2 h) := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    by_cases low : h < 2
    · have e : h = 1 := by omega
      rw [Nat.log_of_lt low,e,Nat.cast_one]
      exact .stop
    have hh : 2 ≤ h := by omega
    rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) hh]
    have sub := ih (h/2) (by omega) (by omega)
    rw [show ((h/2 : ℕ):ℤ) = (h:ℤ)/2 by omega] at sub
    exact .next (by omega) (fun j _ _ => (inward _ j).1) sub

theorem far_queries {s : Set Form} {δ D q : ℕ} (h : Spacing s δ D)
    (r : PositiveRun s q) (start : Far r) :
    q + 3 ≤ 4 + Nat.log 4 D := by
  cases q with
  | zero => omega
  | succ j =>
    have he := Nat.le_log_of_pow_le (by decide : 1<4) (spaced_run h r start)
    omega

end ParametricIntersections
