module
public import JointNeutrality.Ancestry
public import JointNeutrality.Examples
import Mathlib.Tactic
@[expose] public noncomputable section
namespace JointNeutrality
open Finset
open scoped Classical

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]

theorem scale_ratio (v x r : ℝ) (pos : 0 < v) :
    (v*x) / Real.sqrt (v^2*r) = x / Real.sqrt r := by
  rw [Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq pos.le,
    mul_div_mul_left _ _ pos.ne']

theorem reference_scale (v x : ℝ) (z : I → ℝ) (pos : 0 < v) :
    (v*x) / Real.sqrt ((∑ i, (v*z i)^2) / (Fintype.card I : ℝ)) =
      x / Real.sqrt ((∑ i, (z i)^2) / (Fintype.card I : ℝ)) := by
  simp only [mul_pow, ← mul_sum, mul_div_assoc (v^2)]
  exact scale_ratio v x _ pos

theorem common_founder (P : I → X → ℝ) (w : I → ℝ) (p : X → ℝ)
    (one : ∑ i, w i = 1) (same : ∀ i x, P i x = p x)
    (W : (I × X) → (I × X) → ℝ) :
    let d := fun a : I × X => P a.1 a.2 - ∑ i, w i * P i a.2
    (∑ a, ∑ b, d a * W a b * d b) = 0 := by
  simp [same, ← sum_mul, one]

theorem shared_scale (μ ν A B k : ℝ) :
    (k * μ * A) * (ν * B) - (ν * A) * (μ * B) =
      (k-1) * μ * ν * A * B := by
  ring

theorem independent (p : X → ℝ) (q : Y → ℝ) (f : X → ℝ) (g : Y → ℝ) :
    mean (fun z : X × Y => p z.1 * q z.2) (fun z => f z.1 * g z.2) =
      mean p f * mean q g := by
  unfold mean
  rw [Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  ring

theorem reference_choice (w : I → ℝ) (K : I → X → ℝ) (f : X → ℝ) (α : ℝ)
    (hw : law w) (exactSize : ∀ i, mean (K i) f = α) : mean (mix w K) f = α := by
  rw [mean_mix]
  change (∑ i, w i * mean (K i) f) = α
  simp only [exactSize, ← sum_mul, hw.2, one_mul]

end JointNeutrality
