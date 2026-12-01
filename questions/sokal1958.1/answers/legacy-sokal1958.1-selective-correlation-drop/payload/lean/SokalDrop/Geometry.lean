module
public import SokalDrop.Defs
import Mathlib.Tactic

public noncomputable section
namespace SokalDrop
open scoped InnerProductSpace BigOperators
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem projection_eval (axis azimuth fixed : E) (u : ℝ) :
    eval (projection axis azimuth fixed) u = ⟪point axis azimuth u, fixed⟫_ℝ := by
  simp [eval, projection, point, real_inner_smul_left, inner_add_left, mul_comm]

theorem edge_eval {J : Type*} [DecidableEq J] (target : J) (known : J → E)
    (axis azimuth : E) (u : ℝ) {i j : J} (hij : i ≠ j) :
    eval (edge target known axis azimuth i j) u =
      ⟪direction target known axis azimuth u i,direction target known axis azimuth u j⟫_ℝ := by
  by_cases hi : i = target
  · subst i
    simp [edge, direction, Ne.symm hij, projection_eval]
  · by_cases hj : j = target
    · subst j
      simp [edge, direction, hi, projection_eval, real_inner_comm]
    · simp [edge, direction, hi, hj, eval, constant]

theorem mean_eval {J : Type*} (s : Finset J) (f : J → Form) (u : ℝ) :
    eval (meanForm s f) u = (∑ i ∈ s, eval (f i) u) / s.card := by
  simp only [eval, meanForm, Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

theorem score_resultant {J : Type*} (s : Finset J) (known : J → E) (v : E) :
    (∑ i ∈ s, ⟪v,known i⟫_ℝ) / s.card = ⟪v, resultant s known⟫_ℝ := by
  simp [resultant, inner_smul_right, inner_sum, div_eq_inv_mul]

theorem axial_score {axis azimuth : E} {ρ : ℝ} (haxis : ⟪axis,axis⟫_ℝ = 1)
    (haz : ⟪azimuth,axis⟫_ℝ = 0) (u : ℝ) :
    ⟪point axis azimuth u, ρ • axis⟫_ℝ = ρ * coord u := by
  simp only [point, inner_smul_right, inner_add_left, real_inner_smul_left, haxis, haz,
    mul_one, mul_zero, add_zero]

theorem zero_resultant {J : Type*} (s : Finset J) (known : J → E)
    (h : resultant s known = 0) (v : E) : (∑ i ∈ s, ⟪v,known i⟫_ℝ) / s.card = 0 := by
  simp [score_resultant, h]

theorem halfAngle_covers {u : ℝ} (hu : 0 < u) (h1 : u ≤ 1) :
    ∃ z : ℝ, 0 ≤ z ∧ halfAngle z = u := by
  have hn : 0 ≤ (1-u)/u := div_nonneg (sub_nonneg.mpr h1) hu.le
  refine ⟨Real.sqrt ((1-u)/u), Real.sqrt_nonneg _, ?_⟩
  rw [halfAngle, Real.sq_sqrt hn]
  field_simp
  ring

theorem quadratic_eval (f : Form) {z : ℝ} (hz : 0 ≤ z) :
    eval f (halfAngle z) = quadratic f z / (1+z^2) := by
  have hp : 0 < 1+z^2 := by positivity
  have hc : coord (halfAngle z) = (1-z^2)/(1+z^2) := by
    unfold coord halfAngle
    field_simp
    ring
  have hs : crossCoord (halfAngle z) = 2*z/(1+z^2) := by
    unfold crossCoord
    rw [hc]
    have he : 1 - ((1-z^2)/(1+z^2))^2 = (2*z/(1+z^2))^2 := by
      field_simp
      ring
    rw [he, Real.sqrt_sq (by positivity)]
  rw [eval, hc, hs, quadratic]
  field_simp
  ring

end SokalDrop
