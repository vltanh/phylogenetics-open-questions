module
public import LCSThreshold.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LCSThreshold
open Finset
open scoped Classical

theorem exp_product {α : Type} [Fintype α] (m : ℕ) (f : α → ℝ) :
    avg (fun x : Fin m → α => Real.exp (∑ i, f (x i))) =
      (avg (fun a => Real.exp (f a))) ^ m := by
  have h := Fintype.prod_sum (κ := fun _ : Fin m => α) (fun _ x => Real.exp (f x))
  simp only [prod_const, card_univ, Fintype.card_fin] at h
  simp only [avg, Real.exp_sum, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, div_pow, h]

theorem exp_bound {α : Type} [Fintype α] (f : α → ℝ) (E : α → Prop) (a : ℝ)
    (hit : ∀ x, E x → a ≤ f x) :
    uniformProbability E ≤ Real.exp (-a) * avg (fun x => Real.exp (f x)) := by
  unfold uniformProbability avg
  rw [← mul_div_assoc, mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ = ∑ _ ∈ univ.filter E, (1 : ℝ) := by simp
    _ ≤ ∑ x ∈ univ.filter E, Real.exp (-a) * Real.exp (f x) := by
      refine sum_le_sum fun x hx => ?_
      rw [← Real.exp_add, Real.one_le_exp_iff, add_comm, ← sub_eq_add_neg]
      exact sub_nonneg.mpr (hit x (mem_filter.mp hx).2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
      (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le

theorem log_average {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) :
    Real.exp (avg f) ≤ avg (fun x => Real.exp (f x)) := by
  have hn : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have unit : (∑ _ : α, (Fintype.card α : ℝ)⁻¹) = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn]
  have h := convexOn_exp.map_sum_le (fun _ _ => by positivity) unit
    (fun x _ => Set.mem_univ (f x))
  simpa only [avg, smul_eq_mul, ← mul_sum, div_eq_inv_mul] using h

end LCSThreshold
