import FlowBounds.Flows

noncomputable section
open scoped BigOperators
open Finset

namespace FlowBounds

variable {H : Type*} [Fintype H]

theorem gap_identity (c : ℝ) (A B f : H → ℝ) :
    upperSquared c A B - lowerSquared c A B f = deficit A B f := by
  unfold upperSquared lowerSquared deficit
  calc
    _ = ∑ h, ((A h + B h) ^ 2 -
        (A h ^ 2 + B h ^ 2 + 2 * A h * B h * f h)) := by
      rw [Finset.sum_sub_distrib]
      ring
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      ring

theorem baseline_le_lower (c : ℝ) (A B f : H → ℝ)
    (hA : ∀ h, 0 ≤ A h) (hB : ∀ h, 0 ≤ B h) (hf : ∀ h, 0 ≤ f h) :
    c + ∑ h, (A h ^ 2 + B h ^ 2) ≤ lowerSquared c A B f := by
  unfold lowerSquared
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro h _
  have hp := mul_nonneg (mul_nonneg (hA h) (hB h)) (hf h)
  nlinarith

theorem lower_le_upper (c : ℝ) (A B f : H → ℝ)
    (hA : ∀ h, 0 ≤ A h) (hB : ∀ h, 0 ≤ B h) (hf : ∀ h, f h ≤ 1) :
    lowerSquared c A B f ≤ upperSquared c A B := by
  unfold lowerSquared upperSquared
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro h _
  have hp := mul_nonneg (mul_nonneg (hA h) (hB h)) (sub_nonneg.mpr (hf h))
  nlinarith

theorem lower_monotone (c : ℝ) (A B f g : H → ℝ)
    (hA : ∀ h, 0 ≤ A h) (hB : ∀ h, 0 ≤ B h) (hfg : ∀ h, f h ≤ g h) :
    lowerSquared c A B f ≤ lowerSquared c A B g := by
  unfold lowerSquared
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro h _
  have hp := mul_nonneg (mul_nonneg (hA h) (hB h)) (sub_nonneg.mpr (hfg h))
  nlinarith

theorem full_flow_exact (c : ℝ) (A B : H → ℝ) :
    lowerSquared c A B (fun _ => 1) = upperSquared c A B := by
  unfold lowerSquared upperSquared
  congr 1
  apply Finset.sum_congr rfl
  intro h _
  ring

/-- A uniform missing-flow fraction gives an explicit squared relative guarantee. -/
theorem uniform_deficit_bound (c δ : ℝ) (A B f : H → ℝ)
    (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hA : ∀ h, 0 ≤ A h) (hB : ∀ h, 0 ≤ B h)
    (hf : ∀ h, 1 - δ ≤ f h) :
    (1 - δ / 2) * upperSquared c A B ≤ lowerSquared c A B f := by
  have hterm (h : H) :
      (1 - δ / 2) * (A h + B h) ^ 2 ≤
        A h ^ 2 + B h ^ 2 + 2 * A h * B h * f h := by
    have hprod := mul_nonneg (mul_nonneg (hA h) (hB h)) (sub_nonneg.mpr (hf h))
    have hsq := mul_nonneg hδ (sq_nonneg (A h - B h))
    nlinarith
  have hs := Finset.sum_le_sum (fun h (_ : h ∈ Finset.univ) => hterm h)
  have hcommon := mul_nonneg hδ hc
  unfold upperSquared lowerSquared
  rw [mul_add, Finset.mul_sum]
  nlinarith

/-- Squared interval endpoints certify a relative error without dividing by a
possibly zero lower bound. This also treats coincident input trees. -/
theorem certified_relative_error {D U2 L2 ε : ℝ}
    (hD : 0 ≤ D) (hU : 0 ≤ U2) (hε : 0 ≤ ε)
    (hlower : L2 ≤ D ^ 2) (hstop : U2 ≤ (1 + ε) ^ 2 * L2) :
    Real.sqrt U2 ≤ (1 + ε) * D := by
  have hp : 0 ≤ (1 + ε) ^ 2 := sq_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hlower hp
  have hs := Real.sq_sqrt hU
  have hright : 0 ≤ (1 + ε) * D := mul_nonneg (by linarith) hD
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) hright).mp
  nlinarith

/-- Coincidence of the two squared bounds forces exact distance. -/
theorem exact_of_full_flow {D : ℝ} (c : ℝ) (A B : H → ℝ)
    (hlower : lowerSquared c A B (fun _ => 1) ≤ D ^ 2)
    (hupper : D ^ 2 ≤ upperSquared c A B) : D ^ 2 = upperSquared c A B := by
  rw [full_flow_exact] at hlower
  exact le_antisymm hupper hlower

/-- The coefficient 1/2 in the uniform guarantee is attained by one balanced
block. Thus no better coefficient follows from just the missing-flow fraction. -/
theorem balanced_block_sharp (δ : ℝ) :
    upperSquared (H := Unit) 0 (fun _ => 1) (fun _ => 1) = 4 ∧
    lowerSquared (H := Unit) 0 (fun _ => 1) (fun _ => 1) (fun _ => 1 - δ) = 4 - 2 * δ := by
  constructor <;> simp [upperSquared, lowerSquared] <;> ring

end FlowBounds
