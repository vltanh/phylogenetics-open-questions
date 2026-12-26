module
public import LinkedNeutrality.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LinkedNeutrality
open Finset
open scoped Classical

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]

theorem laws (p : X → ℝ) (D : X → Prop) (nn : ∀ x, 0 ≤ p x)
    (pos : 0 < total (selected p D)) : prob (cond p D) := by
  constructor
  · intro x
    exact div_nonneg (ite_nonneg (nn x) le_rfl) pos.le
  rw [cond, total]
  simp only [normalized, ← sum_div]
  exact div_self pos.ne'

theorem conditional_score (p f : X → ℝ) (D : X → Prop) :
    mean (cond p D) f = mean (selected p D) f / total (selected p D) := by
  simp only [mean, cond, normalized, div_mul_eq_mul_div, sum_div]

theorem sum_push (p : X → ℝ) (s : X → Y) (f : Y → ℝ) :
    mean (push p s) f = mean p (f ∘ s) := by
  simp only [mean, push, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

theorem push_law (p : X → ℝ) (s : X → Y) (hp : prob p) : prob (push p s) := by
  constructor
  · intro y
    exact sum_nonneg fun x _ => ite_nonneg (hp.1 x) le_rfl
  have h : total (push p s) = total p := by
    simpa [mean, total, Function.comp_def] using sum_push p s (fun _ => 1)
  exact h.trans hp.2

omit [Fintype Y] in
theorem push_select (p : X → ℝ) (s : X → Y) (D : Y → Prop) :
    push (selected p (D ∘ s)) s = selected (push p s) D := by
  funext y
  rw [push, selected, push, ite_sum_zero]
  apply sum_congr rfl
  intro x _
  by_cases h : s x = y <;> simp [selected, h]

theorem mix_valid (P : I → X → ℝ) (w : I → ℝ) (f : X → ℝ) (α : ℝ)
    (hw : ∀ i, 0 ≤ w i) (level : valid P f α) :
    mean (combine w P) f ≤ α * total (combine w P) := by
  calc
    _ = ∑ i, w i * mean (P i) f := by
      simp only [mean, combine, sum_mul, mul_sum, mul_assoc]
      exact sum_comm
    _ ≤ ∑ i, w i * (α * total (P i)) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (level.2 i) (hw i)
    _ = _ := by
      simp only [total, combine, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem remove_common (p : X → ℝ) (c : ℝ) (hc : 0 < c) :
    normalized (fun x => c * p x) = normalized p := by
  funext x
  simp only [normalized, total, ← mul_sum]
  exact mul_div_mul_left _ _ hc.ne'

end LinkedNeutrality
