module
public import SkeletonLaw.Escape
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SkeletonLaw
open Finset Real Filter Topology
open scoped Classical

theorem balance (n t κ e s b k : ℕ) (tree : 1 + 2*t + e + κ = t+n+2*κ)
    (children : b + κ + 1 = n+t) (visible : k+s = κ + b)
    (ordinary : t ≤ b) :
    b-t = defect n κ ∧ 3*(n-1)-k = defect n κ + e + s := by
  unfold defect
  omega

theorem localWeight (t : ℕ) (f e : ℝ) (ht : 2 ≤ t)
    (hf : f = 0 ∨ f = 1) (he : e = 0 ∨ e = 1) :
    0 < localRatio t f e ∧ localRatio t f e ≤ 1 := by
  have p : (2:ℝ) ≤ t := by exact_mod_cast ht
  have a : (1:ℝ) ≤ 2*(t:ℝ)-3 := by linarith
  have g : 1 / (2 * (2*(t:ℝ)-3)) ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have u : 0 < 2*(2*(t:ℝ)-3) := by linarith
  have d := one_div_pos.mpr u
  unfold localRatio
  dsimp only
  rcases hf with rfl|rfl <;> rcases he with rfl|rfl <;>
    constructor
  all_goals
    first
    | apply div_pos <;> nlinarith
    | rw [div_le_one (by nlinarith)]; nlinarith

theorem intensity (x C D E X Λ : ℝ)
    (hx : 0 < x) (hd : 0 < D) (hX : 0 < X) (hL : 0 < Λ)
    (eq : X = x - C / D) :
    X/x * (1-X/x) / (Λ*X/D) * (Λ*C*E / D^3) = C^2 * E / (x^2 * D^3) := by
  have h : 1-X/x = C/(D*x) := by rw [eq]; field_simp; ring
  rw [h]
  field_simp

theorem optIdentity (x C D X Λ r P : ℝ) (hd : 0 < D) (hX : 0 < X)
    (hL : 0 < Λ) (hc : 0 < C) (hp : P = -log X) (hr : r = x*D/C-1) :
    r*P + log C + log (D/C) + log (Λ*X/D) = log Λ + (x*D/C-2)*P := by
  rw [log_div (by positivity) (by positivity),log_div (by positivity) (by positivity),
      log_mul hL.ne' hX.ne',hr,hp]
  ring

theorem tangent (y a : ℝ) (hy : 0 < y) (ha : 0 < a) :
    0 ≤ y/a-1-log (y/a) ∧
    log y = log a + (y-a)/a - (y/a-1-log (y/a)) := by
  constructor
  · exact sub_nonneg.mpr (log_le_sub_one_of_pos (by positivity))
  rw [log_div hy.ne' ha.ne',sub_div,div_self ha.ne']
  ring

end SkeletonLaw
