module
public import MixtureRisk.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace MixtureRisk
open Finset
open scoped Classical

variable {I : Type} [Fintype I]

private lemma log_gain (x : ℝ) (hx : 0 ≤ 1 + 2*x) :
    x - 2*x^2 ≤ Real.log (1+x) := by
  have pos : 0 < 1+x := by linarith
  have low := Real.log_le_sub_one_of_pos (inv_pos.mpr pos)
  rw [Real.log_inv] at low
  have bound : (1+x)⁻¹ ≤ 1 - x + 2*x^2 := by
    rw [inv_le_iff_one_le_mul₀ pos]
    linarith only [mul_nonneg (sq_nonneg x) hx]
  linarith

theorem gain (p a z : I → ℝ) (δ : ℝ) (hp : law p) (ha : ∀ i, 0 < a i)
    (lo : ∀ i, -1 ≤ z i) (hd : 0 ≤ δ) (cap : δ ≤ 1/2) :
    score p a + δ * mean p z - 2*δ^2 * mean p (fun i => (z i)^2) ≤
      score p (fun i => a i * (1+δ*z i)) := by
  unfold score mean
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  have hx : 0 ≤ 1 + 2*(δ*z i) := by
    linarith only [cap, mul_le_mul_of_nonneg_left (lo i) hd]
  have pos : 0 < 1+δ*z i := by linarith
  simp only [Real.log_mul (ha i).ne' pos.ne']
  linarith only [mul_le_mul_of_nonneg_left (log_gain _ hx) (hp.1 i)]

theorem improve (p a z : I → ℝ) (hp : law p) (ha : ∀ i, 0 < a i)
    (lo : ∀ i, -1 ≤ z i) (good : 0 < mean p z) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
      score p a < score p (fun i => a i * (1+δ*z i)) := by
  let v := mean p (fun i => (z i)^2)
  have hv : 0 ≤ v := sum_nonneg fun i _ => mul_nonneg (hp.1 i) (sq_nonneg (z i))
  have pos : 0 < 4*(1+v) := by positivity
  let δ := min (1/2) (mean p z / (4*(1+v)))
  have hd : 0 < δ := lt_min (by norm_num) (div_pos good pos)
  have cap : δ ≤ 1/2 := min_le_left _ _
  have small : δ * (4*(1+v)) ≤ mean p z := (le_div_iff₀ pos).mp (min_le_right _ _)
  have strict : 0 < mean p z - 2*δ*v := by linarith only [small, hd, good]
  refine ⟨δ, hd, cap, lt_of_lt_of_le ?_ (gain p a z δ hp ha lo hd.le cap)⟩
  change score p a < score p a + δ * mean p z - 2*δ^2 * v
  linarith only [mul_pos hd strict]

end MixtureRisk
